(function () {
  "use strict";
  const options = { hideCoupons: true, hideAI: true, cleanCorners: true };
  const isMap = x => x && typeof x === "object" && !Array.isArray(x);
  function cleanHome(data) {
    const modules = data.data;
    const tree = data.hierarchy && data.hierarchy.structure;
    const floatId = "s_vertical_homepage_ai_ask_float";
    let floatChanged = false;
    if (options.hideAI && data.container && Array.isArray(data.container.data)) {
      const templates = data.container.data;
      const keep = templates.filter(t => !(t && /home_ai_travel_partner/.test(t.url)));
      if (keep.length !== templates.length) { data.container.data = keep; floatChanged = true; }
    }
    if (options.hideAI && isMap(data.global)) {
      const g = data.global;
      if (floatId in g) { delete g[floatId]; floatChanged = true; }
      const controls = g.s_vertical_homepage_bottom_float_control;
      if (Array.isArray(controls)) for (const control of controls) {
        if (control && Array.isArray(control.floatPriority) && control.floatPriority.includes(floatId)) {
          control.floatPriority = control.floatPriority.filter(id => id !== floatId);
          floatChanged = true;
        }
      }
    }
    if (options.hideAI && isMap(data.dataSourceResult) && "ds_home_ai_ask_entrance" in data.dataSourceResult) {
      delete data.dataSourceResult.ds_home_ai_ask_entrance;
      floatChanged = true;
    }
    if (!isMap(modules) || !isMap(tree)) return floatChanged;
    const drop = new Set();
    const sources = new Set();
    const rules = [
      [/^s_vertical_homepage_banner_2022_big$/, "ds_home_crm_banner"],
      [/^s_vertical_homepage_capsule_one_plus_three_2022$/, "ds_home_app_capsule_aggregation"],
      [/^s_vertical_homepage_1_4_enter$/, "ds_home_app_14"],
      [/guess_you_like|guessyoulike|guess_item/i, "ds_guessyoulike_home_first_tab"]
    ];
    if (options.hideAI) rules.push([/^s_vertical_homepage_home_ai_travel_partner$/, "ds_home_travel_partner"]);
    const coupon = modules.s_vertical_homepage_fresh_2025;
    if (options.hideCoupons && coupon && coupon.fields && (coupon.fields.couponList || coupon.fields.couponInfo))
      rules.push([/^s_vertical_homepage_fresh_2025$/, "ds_home_app_new_crowd_module_2025"]);
    for (const key of Object.keys(modules)) {
      for (const [pattern, source] of rules) {
        if (pattern.test(key)) { drop.add(key); sources.add(source); break; }
      }
    }
    for (const id of drop) { delete modules[id]; delete tree[id]; }
    for (const id of Object.keys(tree)) {
      if (Array.isArray(tree[id])) tree[id] = tree[id].filter(child => !drop.has(child));
    }
    if (isMap(data.dataSourceResult)) {
      for (const key of sources) delete data.dataSourceResult[key];
    }
    let changed = floatChanged || drop.size > 0;
    const grid = modules.s_vertical_homepage_kingkong_2023;
    const items = grid && grid.fields && grid.fields.kingKong;
    if (options.cleanCorners && Array.isArray(items)) {
      for (const item of items) {
        if (!isMap(item)) continue;
        for (const key of ["corner", "longCorner", "dynamicCorner"]) {
          if (key in item) { delete item[key]; changed = true; }
        }
      }
    }
    return changed;
  }
  // 仅用于独立的飞猪帮帮面板，保留空布局根节点及协议元数据。
  function clearPanel(data) {
    const tree = data.hierarchy;
    const root = tree && tree.root;
    if (root !== "root" || !isMap(tree.structure) || !isMap(data.data)) return false;
    const stub = data.data.root;
    data.data = stub ? {root: stub} : {};
    tree.structure = {root: []};
    if (isMap(data.container) && Array.isArray(data.container.data)) data.container.data = [];
    if (isMap(data.dataSourceResult)) data.dataSourceResult = {};
    if (isMap(data.global)) {
      for (const key of Object.keys(data.global)) {
        if (/^s_vertical_homepage_(?:fliggy_)?ai/.test(key)) delete data.global[key];
      }
    }
    // 增量面板响应也显式下发空标签，避免缺省字段沿用旧值。
    if (isMap(data.global)) {
      data.global.s_vertical_homepage_aiaskpanel_tab = [];
      data.global.s_vertical_homepage_ai_help = [{
        success: true, tabs: [], miniQuery: [], proQuery: [], recommendQueries: {},
        officialAssistantList: [], hasUrgencyTask: false
      }];
    }
    return true;
  }
  // 底栏配置独立下发。仅移除帮帮按钮和其他标签携带的面板配置。
  function cleanTabbar(data) {
    if (!Array.isArray(data.result)) return false;
    let changed = false;
    for (const entry of data.result) {
      const bar = entry && entry.tabbar;
      if (!bar || !Array.isArray(bar.icons)) continue;
      const keep = bar.icons.filter(icon => !(icon && (icon.tabId === "AIAsk" ||
        icon.textNormal === "飞猪帮帮" || icon.textSelected === "飞猪帮帮")));
      if (keep.length !== bar.icons.length) { bar.icons = keep; changed = true; }
      for (const icon of keep) {
        if (isMap(icon) && "aiPanelInfo" in icon) { delete icon.aiPanelInfo; changed = true; }
      }
    }
    return changed;
  }
  function clearScenes(data) {
    let changed = false;
    // 保留首页场景标识，显式关闭面板，其他频道维持 v1.3 的过滤。
    if (Array.isArray(data.channelSceneList) && data.channelSceneList.length) {
      const home = data.channelSceneList.filter(row => isMap(row) &&
        (row.description === "首页AI面板" || (/^181\.9476855(?:\.|$)/.test(row.pageSpm) &&
        /^journey_ask_(?:table|table_horizontal|float)$/.test(row.channelCode))));
      for (const row of home) { row.status = 0; row.isAiPanel = 0; }
      data.channelSceneList = home;
      changed = true;
    }
    if (Array.isArray(data.panelControlList) && data.panelControlList.length) {
      data.panelControlList = []; changed = true;
    }
    return changed;
  }
  // 我的页限定处理。保留普通券包、会员里程、订单及工具区。
  function cleanMine(data) {
    const encoded = typeof data.newData === "string";
    const mine = encoded ? JSON.parse(data.newData) : data.newData;
    if (!isMap(mine)) return false;
    let changed = false;
    for (const key of ["myWallet", "coupon365"]) {
      if (key in mine) { delete mine[key]; changed = true; }
    }
    if (Array.isArray(mine.h5IframeCards)) {
      const keep = mine.h5IframeCards.filter(card => !(isMap(card) &&
        (/^challengeActFor[0-9]+$/.test(card.code) ||
         /[\/]trip[\/]rx-member-center-webview[\/]pages[\/]home(?:[?#]|$)/.test(card.h5Url))));
      if (keep.length !== mine.h5IframeCards.length) {
        mine.h5IframeCards = keep; changed = true;
      }
    }
    if (changed && encoded) data.newData = JSON.stringify(mine);
    return changed;
  }
  // 我的页专用卡片接口与共享推荐流。保留原有 ret、success 和错误信息。
  function cleanCards(data, mine) {
    const failed = o => o && (o.success === false || o.success === "false");
    if (failed(data) || failed(data.data)) return false;
    if (mine) {
      if (!Array.isArray(data.recommendCardInfos) || !data.recommendCardInfos.length) return false;
      data.recommendCardInfos = [];
      return true;
    }
    const page = data.data;
    if (!isMap(page) || !isMap(page.feeds) || !Array.isArray(page.feeds.data)) return false;
    // 与「我的」轮播相同的 SPM 前缀。其他页面的商品不处理。
    const items = page.feeds.data;
    const keep = items.filter(item => !(item && /^181\.8844147\./.test(item.spm)));
    if (keep.length === items.length) return false;
    page.feeds.data = keep;
    if (!keep.length) {
      page.isEnd = true;
      if (isMap(page.firstTabs) && Array.isArray(page.firstTabs.data)) page.firstTabs.data = [];
    }
    return true;
  }
  function cleanDetail(node) {
    if (!node || typeof node !== "object") return false;
    let changed = false;
    if (Array.isArray(node)) {
      for (let i = node.length - 1; i >= 0; i--) {
        if (node[i] && node[i].title === "看了又看") { node.splice(i, 1); changed = true; }
      }
    }
    for (const k of Object.keys(node)) if (cleanDetail(node[k])) changed = true;
    return changed;
  }
  function processBody() {
    const raw = $response.body;
    if (typeof raw !== "string" || !/^\s*\{/.test(raw)) return {};
    const json = JSON.parse(raw);
    const data = json.data;
    if (!isMap(data) || (Array.isArray(json.ret) && json.ret.some(v => /^FAIL/.test(v)))) return {};
    const match = $request.url.match(/\/gw\/(mtop\.[\w.]+)\//i);
    if (!match || (json.api && json.api.toLowerCase() !== match[1].toLowerCase())) return {};
    let changed = false;
    switch (match[1].toLowerCase()) {
      case "mtop.fliggy.guide.pattern.route":
      case "mtop.fliggy.ssif.pattern.home":
        changed = cleanHome(data); break;
      case "mtop.fliggy.homepage.queryatmosphere":
        if (options.hideAI) changed = cleanTabbar(data);
        break;
      case "mtop.fliggy.ssif.pattern.ai.panel":
        if (options.hideAI) changed = clearPanel(data);
        break;
      case "mtop.alitrip.fliggy.channel.ai.panel.scene.config":
        if (options.hideAI) changed = clearScenes(data);
        break;
      case "mtop.fliggy.crm.screen.emergencyshutdown":
        if (isMap(data.data) && data.data.needShutDown === false) {
          data.data.needShutDown = true; changed = true;
        }
        break;
      case "mtop.fliggy.crm.screen.availablesplashstrategies":
        // 保留接口成功标志、服务时间和其他元数据，只清空策略与广告位。
        if (isMap(data.ctx) && Array.isArray(data.ctx.strategyMessages) && data.ctx.strategyMessages.length) {
          data.ctx.strategyMessages = []; changed = true;
        }
        if (isMap(data.data) && Array.isArray(data.data.seat) && data.data.seat.length) {
          data.data.seat = []; changed = true;
        }
        break;
      case "mtop.trip.my.recommendcard":
        changed = cleanCards(data, true); break;
      case "mtop.fliggy.recommend.common.guess.tab.feeds":
        changed = cleanCards(data, false); break;
      case "mtop.trip.my.myzonemiscnew":
        changed = cleanMine(data); break;
      case "mtop.trip.badge.query":
        if (Array.isArray(data.badgeDTOList) && data.badgeDTOList.length) {
          data.badgeDTOList = []; changed = true;
        }
        break;
      case "mtop.trip.search.hotword.rax":
        json.data = []; changed = true; break;
      case "mtop.fliggy.traveldetail.ultron.detail.thirdscreen.get":
        changed = cleanDetail(data); break;
    }
    return changed ? {body: JSON.stringify(json)} : {};
  }
  let result = {};
  try { result = processBody(); } catch (_) { /* 无法识别的内容原样放行 */ }
  $done(result);
})();
