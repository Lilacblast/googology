// BMS 与投影互译 v4.4.4
var BMSProjection = (() => {
  var __defProp = Object.defineProperty;
  var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
  var __getOwnPropNames = Object.getOwnPropertyNames;
  var __hasOwnProp = Object.prototype.hasOwnProperty;
  var __export = (target, all) => {
    for (var name2 in all)
      __defProp(target, name2, { get: all[name2], enumerable: true });
  };
  var __copyProps = (to, from, except, desc) => {
    if (from && typeof from === "object" || typeof from === "function") {
      for (let key of __getOwnPropNames(from))
        if (!__hasOwnProp.call(to, key) && key !== except)
          __defProp(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc(from, key)) || desc.enumerable });
    }
    return to;
  };
  var __toCommonJS = (mod) => __copyProps(__defProp({}, "__esModule", { value: true }), mod);

  // Translator.mjs
  var Translator_exports = {};
  __export(Translator_exports, {
    compare: () => compare4,
    compareProjection: () => compareProjection,
    evaluate: () => fromTree,
    fromBMS: () => fromBMS,
    fundamental: () => fundamental3,
    isLimit: () => isLimit2,
    parseMatrix: () => parseMatrix,
    print: () => print2,
    printMatrix: () => printMatrix,
    readClosed: () => readClosed,
    reconstruct: () => reconstruct,
    toBMS: () => toBMS,
    toColumns: () => toColumns,
    toProjection: () => toProjection,
    translate: () => translate,
    version: () => version
  });

  // Scoped.mjs
  function addWeight(x, y) {
    if (typeof x === "number" && typeof y === "number" && Number.isSafeInteger(x + y)) return x + y;
    return BigInt(x) + BigInt(y);
  }
  function put(a, p, q, r) {
    const i = a.length;
    const level = (x, j) => x < 0 ? 0 : a[x].level[j] + 1;
    const node = { p, q, r, level: [level(p, 0), level(q, 1), level(r, 2)] };
    node.middle = addWeight(1 + node.level[2], q < 0 ? 0 : a[q].middle);
    node.weight = addWeight(node.middle, p < 0 ? 0 : a[p].weight);
    a.push(node);
    return i;
  }
  var none = -1;
  var access = (a, top, name2, j, field) => {
    if (name2 === 0) return none;
    let i = top;
    while (i >= 0 && a[i].level[j] + 1 > name2) i = a[i][field];
    if (i < 0 || a[i].level[j] + 1 !== name2)
      throw new SyntaxError("Name out of scope at call " + (a.length + 1) + ", " + field + "=" + name2);
    return i;
  };
  function call(a, p, b, c) {
    const q = access(a, p, b, 1, "q");
    const r = access(a, q, c, 2, "r");
    return put(a, p, q, r);
  }
  function decode(columns2) {
    const a = [], stack = [];
    for (const col of columns2) {
      const [d = 0, b = 0, c = 0] = col;
      if (col.slice(3).some((v) => v !== 0) || ![d, b, c].every((v) => Number.isSafeInteger(v) && v >= 0) || d > stack.length)
        throw new SyntaxError("Invalid column " + (a.length + 1));
      const p = d ? stack[d - 1] : none;
      stack.length = d;
      stack.push(call(a, p, b, c));
    }
    return a;
  }
  var cmp = (x, y) => x.level[0] - y.level[0] || x.level[1] - y.level[1] || x.level[2] - y.level[2];
  function index(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError("Expected a natural number, got " + n);
  }
  function diagonal(n) {
    index(n);
    const a = [];
    for (let i = 0; i <= n; i++) put(a, i - 1, i - 1, i - 1);
    return a;
  }
  function cut(x) {
    return x.r >= 0 ? x.r : x.q >= 0 ? x.q : x.p;
  }
  function unfold(a, n, stop = Infinity) {
    const leaf = a.pop();
    if (!leaf) return;
    const h = cut(leaf);
    if (h < 0) return;
    const end = a.length, width = end - h, start = a[h];
    let delta = 0;
    for (let k = 0; k < n && a.length < stop; k++) {
      const p = leaf.q < 0 ? start.p : leaf.p + delta;
      const q = leaf.r < 0 ? start.q : leaf.q + delta;
      put(a, p, q, start.r);
      delta += width;
      const shift = (x) => x < h ? x : x + delta;
      for (let j = h + 1; j < end && a.length < stop; j++) {
        const t = a[j];
        put(a, shift(t.p), shift(t.q), shift(t.r));
      }
    }
  }
  function scan(length, relation, visit, target) {
    if (!length) return { ok: true, tree: [] };
    const a = diagonal(length - 1);
    let j = 0;
    while (j < length) {
      const order = j === a.length ? -1 : relation(a[j], j);
      if (order < 0) return { ok: false, column: j + 1, bound: a[j]?.level };
      if (order === 0) {
        j++;
        continue;
      }
      a.length = j + 1;
      if (target && !visit) {
        const x = a[j], goal = target[j].level;
        if (x.q >= 0 && x.level[0] > goal[0]) {
          a.pop();
          put(a, x.p, none, none);
        } else if (x.r >= 0 && x.level[1] > goal[1]) {
          a.pop();
          put(a, x.p, x.q, none);
        }
      }
      const root2 = cut(a[j]);
      const copies = root2 < 0 ? 0 : Math.ceil((length - j) / (j - root2));
      if (visit) visit(j, root2, copies, a[j]);
      if (root2 >= 0) {
        const x = a[j], h = a[root2];
        a.pop();
        put(a, x.q < 0 ? h.p : x.p, x.r < 0 ? h.q : x.q, h.r);
        if (relation(a[j], j) !== 0 || j + 1 === length) continue;
        a[j] = x;
      }
      unfold(a, copies, length);
    }
    return { ok: true, tree: a };
  }
  function recognize(t, visit) {
    return scan(t.length, (x, j) => cmp(x, t[j]), visit, t);
  }

  // Matrix.mjs
  var boundary = [[], [1, 1, 1, 1]];
  function columns(s) {
    if (typeof s !== "string") throw new TypeError("请输入 BMS 文本或二维数组");
    s = s.trim().replaceAll("（", "(").replaceAll("）", ")").replaceAll("，", ",");
    if (!s || s === "∅" || s === "[]") return [];
    if (s.startsWith("[")) return JSON.parse(s);
    if (s === "Limit") throw new RangeError("BMS 的 Limit 超出 0 1111");
    const result = [];
    if (s.startsWith("(")) {
      const pattern = /\(\s*(\d+(?:\s*,\s*\d+)*)?\s*\)\s*/y;
      for (let i = 0; i < s.length; ) {
        pattern.lastIndex = i;
        const match = pattern.exec(s);
        if (!match) throw new SyntaxError("第 " + (result.length + 1) + " 列须写成 (0) 或 (1,1,1) 这样的形式");
        result.push(match[1]?.split(",").map(Number) ?? []);
        i = pattern.lastIndex;
      }
    } else {
      for (const part of s.split(/\s+/)) {
        if (!/^(?:\d|\(\d+\))+$/.test(part))
          throw new SyntaxError("第 " + (result.length + 1) + " 列 " + part + " 不符合 BMS 简写，多位数请加括号");
        result.push(Array.from(part.matchAll(/\((\d+)\)|(\d)/g), (m) => Number(m[1] ?? m[2])));
      }
    }
    return result;
  }
  function normalize(a, i) {
    if (!Array.isArray(a) || !a.every((x) => Number.isSafeInteger(x) && x >= 0))
      throw new TypeError("BMS 第 " + (i + 1) + " 列必须由非负安全整数组成");
    let n = a.length;
    while (n && a[n - 1] === 0) n--;
    return a.slice(0, n);
  }
  function parseMatrix(input) {
    const a = Array.isArray(input) ? input : columns(input);
    if (!Array.isArray(a)) throw new TypeError("BMS 需要矩阵列的数组");
    return Array.from(a, normalize);
  }
  function digit(n) {
    return n < 10 ? String(n) : "(" + n + ")";
  }
  function compact(a) {
    return a.length ? a.map(digit).join("") : "0";
  }
  function printMatrix(matrix, style = "simple") {
    const a = matrix.map(normalize);
    if (style === "matrix") return a.map((x) => "(" + (x.length ? x.join(",") : "0") + ")").join("");
    if (style !== "simple") throw new TypeError("未知 BMS 格式 " + style);
    return a.length ? a.map(compact).join(" ") : "∅";
  }
  function isBoundary(a) {
    return a.length === 2 && !a[0].length && a[1].length === 4 && a[1].every((x) => x === 1);
  }
  function readStandard(a) {
    const high = a.findIndex((x) => x.length > 3);
    if (high >= 0) throw new RangeError("第 " + (high + 1) + " 列出现第四行或更高的非零数，超出 0 1111 前的标准项范围");
    let tree;
    try {
      tree = decode(a);
    } catch (error) {
      const col = Number(error.message.match(/(?:column|call) (\d+)/)?.[1]);
      if (!col) throw error;
      const row = error.message.includes("q=") ? 2 : error.message.includes("r=") ? 3 : 1;
      throw new SyntaxError("第 " + col + " 列 " + compact(a[col - 1]) + " 的第 " + row + " 行找不到对应父列", { cause: error });
    }
    const r = recognize(tree);
    if (!r.ok) throw new SyntaxError("第 " + r.column + " 列 " + compact(a[r.column - 1]) + " 不标准，" + (r.bound ? "此前缀允许的最大列是 " + compact(normalize(r.bound)) : "此前缀不能继续延长"));
    return tree;
  }

  // ../src/Ordinal.mjs
  var number = (value) => ({ kind: "number", value });
  var zero = number(0);
  var one = number(1);
  function natural(n) {
    const value = BigInt(n);
    if (value < 0n) throw new RangeError("自然数不能为负数");
    return value === 0n ? zero : value === 1n ? one : number(value <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(value) : String(value));
  }
  var isZero = (x) => x.kind === "number" && x.value === 0;
  var isOne = (x) => x.kind === "number" && x.value === 1;
  var omega = { kind: "power", exponent: one };
  var isOmega = (x) => x.kind === "power" && isOne(x.exponent);
  var terms = (x) => x.kind === "sum" ? x.terms : isZero(x) ? [] : [x];
  var unit = (x) => x.kind === "multiple" ? x.unit : x.kind === "number" ? one : x;
  var coefficient = (x) => x.kind === "multiple" || x.kind === "number" ? BigInt(x.value) : 1n;
  var leading = (x) => x.kind === "sum" ? x.terms[0] : x;
  var tail = (x) => x.kind === "sum" ? x.terms.at(-1) : x;
  var principal = (x) => ["point", "projection", "indexed", "omegaLayer"].includes(x.kind);
  var log = (x) => {
    const t = unit(leading(x));
    return t.kind === "power" ? t.exponent : isOne(t) ? zero : t;
  };
  var omegaPower = (x) => isZero(x) ? one : isOne(x) ? omega : principal(x) ? x : { kind: "power", exponent: x };
  var same = (a, b) => a === b || compare(a, b) === 0;
  var sign = (a, b) => a === b ? 0 : a < b ? -1 : 1;
  var empty = { tag: 0, top: 0, args: [] };
  var ranks = /* @__PURE__ */ new WeakMap();
  var numberRank = { tag: 2, top: 2, args: [empty] };
  var stronger = (x, y, orders) => !x ? y : !y || compareRanks(x, y, orders) >= 0 ? x : y;
  function pointTag(level, between = false) {
    if (level < 4) return 4 + level + (between ? 0.8 : 0);
    const tag = 2 * level + Number(between);
    return Number.isSafeInteger(tag) ? tag : 2n * BigInt(level) + BigInt(between);
  }
  function rankNode(tag, args = [], frame, coefficient2 = 0n) {
    const lower2 = frame?.lower, scope2 = frame?.label?.tag;
    let top = lower2?.top > tag ? lower2.top : tag;
    let first4 = scope2 === 5 ? Infinity : scope2 ?? Infinity, last2 = scope2 ?? 0, hasOmega = scope2 === 5;
    let support = frame?.label ? void 0 : frame;
    for (const arg of args) {
      if (arg.top > top) top = arg.top;
      support = stronger(support, arg.support);
    }
    for (const node of [lower2, frame?.body, frame?.rest?.body, ...args]) {
      if (!node) continue;
      if (node.hasOmega) hasOmega = true;
      if (node.first < first4) first4 = node.first;
      if (node.last > last2) last2 = node.last;
    }
    let peak;
    if (top > tag) {
      if (lower2?.top === top) peak = lower2.peak ?? lower2;
      for (const arg of args) if (arg.top === top) {
        const base2 = arg.peak ?? arg;
        if (compareRanks(peak, base2) < 0) peak = base2;
      }
    }
    return { tag, top, args, frame, coefficient: coefficient2, lower: lower2, support, first: first4, last: last2, hasOmega, peak };
  }
  function belowLimit(body2, limit) {
    const seen = /* @__PURE__ */ new Set(), stack = [body2];
    let lower2;
    while (stack.length) {
      const node = stack.pop();
      if (seen.has(node)) continue;
      seen.add(node);
      if (compareRanks(node, limit) < 0) {
        if (compareRanks(lower2, node) < 0) lower2 = node;
        continue;
      }
      const key = node.frame;
      if (key && key !== minimalTicket) {
        if (compareRanks(key.limit, limit) >= 0 && compareRanks(node.lower, limit) < 0) {
          if (compareRanks(lower2, node.lower) < 0) lower2 = node.lower;
        } else stack.push(key.original ?? key.body);
      }
      for (const arg of node.args) stack.push(arg);
    }
    return lower2;
  }
  function originKind(label) {
    const index2 = label.args.at(-1);
    if (index2 === numberRank) return "zero";
    if (index2?.tag !== 1) return "limit index";
    const [unit2, tail2] = index2.args;
    if (unit2 === numberRank) return "finite";
    if (tail2?.tag === 1 && tail2.args[0] === numberRank) return "successor";
    if (tail2 !== numberRank || index2.coefficient > 1n) return "sum";
    return unit2.tag + "/" + (unit2.args.at(-1) === numberRank);
  }
  function scopeOrder(a, b) {
    if (a === b) return 0;
    if (!a || !b) return a ? 1 : -1;
    return compareRanks(a.label, b.label) || sign(!!b.side, !!a.side) || sign(a.band, b.band) || sign(a.above, b.above);
  }
  var frameOrders = /* @__PURE__ */ new WeakMap();
  function makeFrame(body2, label, band, above, rest2, side = false) {
    const result = { body: body2, label, rest: rest2, side, band, above };
    const memo = /* @__PURE__ */ new Map();
    let excluded = rest2;
    const relevant = (n) => n && (label.tag === 5 ? n.hasOmega : n.first <= label.tag && label.tag <= n.last);
    function omit(k) {
      if (scopeOrder(excluded, k) < 0) excluded = k;
    }
    const stack = [body2];
    while (stack.length) {
      const node = stack.at(-1), key = node.frame ?? (node.body && node);
      if (memo.has(node) || node.args && !relevant(node)) {
        stack.pop();
        continue;
      }
      const visible = key && key !== minimalTicket && scopeOrder(key, result) >= 0;
      const sameRange = visible && side === key.side && band === key.band && above === key.above && label.tag === key.label.tag && originKind(label) === originKind(key.label);
      const inherit2 = sameRange && scopeOrder(key.excluded, result) < 0;
      const covered = inherit2 && key.label === label && key.upper && key.upper === node.lower?.frame && !node.lower.args.some(relevant);
      const previous = stack.length;
      if (visible && !inherit2) {
        if (relevant(key.body) && !memo.has(key.body)) stack.push(key.body);
        if (key.rest && !memo.has(key.rest)) stack.push(key.rest);
      }
      if (!covered && relevant(node.lower) && !memo.has(node.lower)) stack.push(node.lower);
      if (node.args) {
        for (const arg of node.args) if (relevant(arg) && !memo.has(arg)) stack.push(arg);
      }
      if (stack.length !== previous) continue;
      let max;
      if (visible) {
        if (inherit2) {
          max = key;
          omit(key.excluded);
        } else {
          max = stronger(memo.get(key.body), memo.get(key.rest), frameOrders);
          if (sameRange) max = { body: key.body, position: key.position, rest: key.rest, upper: max };
        }
      } else if (key && key !== minimalTicket) omit(key);
      if (node.args) for (const arg of node.args) max = stronger(max, memo.get(arg), frameOrders);
      memo.set(node, covered ? max : stronger(max, memo.get(node.lower), frameOrders));
      stack.pop();
    }
    result.upper = memo.get(body2);
    result.excluded = excluded;
    return result;
  }
  function collapse(body2, limit, rest2, scope2, band, start) {
    if (!limit) return { body: body2, upper: body2.support };
    const label = rawRank(scope2);
    const above = compareRanks(body2, normalRank(advancePoint(scope2))) >= 0;
    const retained = rest2 && makeFrame(rest2, label, band, above, void 0, true);
    const local = above && start && compareRanks(body2, normalRank(advancePoint(start))) < 0;
    const step = makeFrame(local ? relativeArgument(body2, BigInt(start.index.value)) : body2, label, band, above, retained);
    if (local) step.original = body2;
    step.lower = belowLimit(body2, limit);
    step.limit = limit;
    return step;
  }
  function knownOrder(a, b, compared) {
    if (a === b) return 0;
    if (!a || !b) return a ? 1 : -1;
    if (a.top !== b.top) return sign(a.top, b.top);
    if (a.peak === b) return 1;
    if (b.peak === a) return -1;
    if (!compared) return;
    const direct = compared.get(a)?.get(b);
    if (direct !== void 0) return direct;
    const reverse = compared.get(b)?.get(a);
    if (reverse !== void 0) return -reverse || 0;
  }
  function* orderOf(a, b, compared) {
    if (a.body) {
      const order2 = (yield [a.body, b.body]) || sign(a.position ?? 0, b.position ?? 0) || (yield [a.rest?.label, b.rest?.label]) || sign(a.rest?.band, b.rest?.band) || sign(a.rest?.above, b.rest?.above) || (yield [a.rest, b.rest]) || (yield [a.upper, b.upper]);
      if (order2 < 0) return (yield [a.upper, b]) >= 0 ? 1 : -1;
      if (order2 > 0) return (yield [b.upper, a]) >= 0 ? -1 : 1;
      return 0;
    }
    if (a.peak && !b.peak) return (yield [a.peak, b]) >= 0 ? 1 : -1;
    if (b.peak && !a.peak) return (yield [b.peak, a]) >= 0 ? -1 : 1;
    while (a.tag === b.tag && (a.tag === 2 || a.tag === pointTag(1) && !a.frame && !b.frame && !a.before && !b.before)) {
      a = a.args[0];
      b = b.args[0];
      const order2 = knownOrder(a, b, compared);
      if (order2 !== void 0) return order2;
    }
    let order = sign(a.tag, b.tag) || sign(a.args.length, b.args.length);
    if (!order) for (let i = 0; i < a.args.length; i++) {
      order = yield [a.args[i], b.args[i]];
      if (!order && i === 0 && a.tag === 1) order = sign(a.coefficient, b.coefficient);
      if (order) break;
    }
    if (!order) order = sign(!!b.before, !!a.before) || (yield [a.frame?.label, b.frame?.label]) || sign(a.frame?.above, b.frame?.above) || (yield [a.frame, b.frame]) || (yield [a.lower, b.lower]);
    if (!order) return 0;
    const [small, large] = order < 0 ? [a, b] : [b, a];
    if ((yield [small.lower, large]) >= 0) return -order;
    for (const arg of small.args) if ((yield [arg, large]) >= 0) return -order;
    return order;
  }
  function compareRanks(a, b, orders) {
    const known = knownOrder(a, b, orders);
    if (known !== void 0) return known;
    const compared = orders ?? /* @__PURE__ */ new Map(), stack = [];
    let result;
    for (; ; ) {
      if (result === void 0) stack.push({ a, b, steps: orderOf(a, b, compared) });
      const job = stack.at(-1);
      const { done, value } = job.steps.next(result);
      if (!done) {
        [a, b] = value;
        result = knownOrder(a, b, compared);
      } else {
        stack.pop();
        if (!stack.length) return value;
        let memo = compared.get(job.a);
        if (!memo) compared.set(job.a, memo = orders ? /* @__PURE__ */ new WeakMap() : /* @__PURE__ */ new Map());
        memo.set(job.b, value);
        result = value;
      }
    }
  }
  function sumRank(head, count, tail2 = empty) {
    return count === 1n && tail2 === empty ? head : rankNode(1, [head, tail2], void 0, count);
  }
  function normalRank(x) {
    const old = ranks.get(x);
    if (old) return old;
    let result;
    switch (x.kind) {
      case "number":
        result = isZero(x) ? empty : sumRank(numberRank, coefficient(x));
        break;
      case "multiple":
        result = sumRank(normalRank(x.unit), coefficient(x));
        break;
      case "sum": {
        result = empty;
        for (let i = x.terms.length - 1; i >= 0; i--) {
          const t = x.terms[i];
          result = sumRank(normalRank(unit(t)), coefficient(t), result);
        }
        break;
      }
      case "power":
      case "point": {
        const layers = [];
        let current = x;
        while ((current.kind === "power" || current.kind === "point") && !ranks.has(current)) {
          layers.push(current);
          current = current.kind === "power" ? current.exponent : current.index;
        }
        result = normalRank(current);
        while (layers.length) {
          const layer = layers.pop();
          result = rankNode(layer.kind === "power" ? 2 : pointTag(layer.level), [result]);
          ranks.set(layer, result);
        }
        break;
      }
      case "indexed":
        result = rankNode(4 + family(x), [normalRank(x.index)]);
        break;
      case "projection":
        result = projectionRank(x);
        break;
      case "cut": {
        result = { ...normalRank(x.point), before: true };
        break;
      }
      case "omegaLayer":
        result = rankNode(Infinity);
        break;
    }
    ranks.set(x, result);
    return result;
  }
  function compare(a, b) {
    return a === b ? 0 : compareRanks(normalRank(a), normalRank(b));
  }
  var compareUnit = compare;
  function multiple(u, n) {
    if (n === 0n) return zero;
    if (n === 1n) return u;
    if (isOne(u)) return natural(n);
    return { kind: "multiple", unit: u, value: n <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(n) : String(n) };
  }
  var join = (xs) => xs.length === 0 ? zero : xs.length === 1 ? xs[0] : { kind: "sum", terms: xs };
  function append(xs, y) {
    if (isZero(y)) return;
    const u = unit(y);
    while (xs.length) {
      const x = xs.at(-1), c = compareUnit(unit(x), u);
      if (c > 0) break;
      xs.pop();
      if (!c) {
        xs.push(multiple(u, coefficient(x) + coefficient(y)));
        return;
      }
    }
    xs.push(y);
  }
  function add(...args) {
    const xs = [];
    for (const t of args) for (const y of terms(t)) append(xs, y);
    return join(xs);
  }
  function difference(a, b) {
    if (isZero(a)) return b;
    const left = terms(a), right = terms(b);
    let i = 0;
    while (i < left.length && i < right.length && same(left[i], right[i])) i++;
    if (i === left.length) return join(right.slice(i));
    if (i === right.length) throw new RangeError("左差的被减数较小");
    const x = left[i], y = right[i], c = compareUnit(unit(x), unit(y));
    if (c < 0) return i ? join(right.slice(i)) : b;
    if (c > 0 || coefficient(x) > coefficient(y)) throw new RangeError("左差的被减数较小");
    return join([multiple(unit(y), coefficient(y) - coefficient(x)), ...right.slice(i + 1)]);
  }
  var times = memoizePair(product);
  function product(x, y) {
    if (isZero(x) || isZero(y)) return zero;
    if (isOne(x)) return y;
    if (isOne(y)) return x;
    const out = [], first4 = leading(x);
    for (const term of terms(y)) {
      if (term.kind === "number") {
        out.push(multiple(unit(first4), coefficient(first4) * coefficient(term)));
        if (x.kind === "sum") out.push(...x.terms.slice(1));
      } else {
        out.push(multiple(omegaPower(add(log(first4), log(term))), coefficient(term)));
      }
    }
    return join(out);
  }
  function divide(x, divisor) {
    const xs = terms(x), quotient = [];
    const d = log(divisor);
    let i = 0;
    for (; i < xs.length && compareUnit(unit(xs[i]), divisor) >= 0; i++) {
      const exponent2 = log(xs[i]);
      const reduced = difference(d, exponent2);
      quotient.push(reduced === exponent2 ? xs[i] : multiple(omegaPower(reduced), coefficient(xs[i])));
    }
    return { quotient: join(quotient), rest: join(xs.slice(i)) };
  }
  var power = memoizePair(ordinalPower);
  function ordinalPower(x, y) {
    if (isZero(y) || isOne(x)) return one;
    if (isZero(x) || isOne(y)) return x;
    if (isOmega(x)) return omegaPower(y);
    if (x.kind !== "number" && x.kind !== "multiple" && x.kind !== "sum")
      return omegaPower(times(log(x), y));
    const { quotient, rest: rest2 } = divide(y, omega);
    let result = omegaPower(x.kind === "number" ? quotient : times(log(x), times(omega, quotient)));
    let base2 = x;
    for (let n = coefficient(rest2); n > 0n; n >>= 1n) {
      if (n & 1n) result = times(result, base2);
      if (n > 1n) base2 = times(base2, base2);
    }
    return result;
  }
  var successor = (x) => add(x, one);
  var isSuccessor = (x) => !isZero(x) && tail(x).kind === "number";
  var isLimit = (x) => !isZero(x) && !isSuccessor(x);
  function predecessor(x) {
    if (!isSuccessor(x)) throw new RangeError("此项没有直接前驱");
    const last2 = natural(coefficient(tail(x)) - 1n);
    return x.kind === "sum" ? add(join(x.terms.slice(0, -1)), last2) : last2;
  }
  var firstPoints = /* @__PURE__ */ new Map();
  function first(level) {
    if (!Number.isSafeInteger(level) || level < 1) throw new RangeError("投影层数须为正整数");
    if (!firstPoints.has(level)) firstPoints.set(level, { kind: "point", level, index: one });
    return firstPoints.get(level);
  }
  var Omega = first(1);
  var alpha = first(2);
  var raw = (subscript, argument) => ({ kind: "projection", subscript, argument });
  var upper = raw(Omega, { kind: "omegaLayer" });
  function family(x) {
    if (x.kind === "point") return x.level;
    switch (x.name) {
      case "Π":
        return 1.1;
      case "OFP":
        return 1.2;
      case "I":
        return 1.4;
      case "IFP":
        return 1.45;
      case "M":
        return 1.5;
      case "MFP":
        return 1.55;
      case "αfp":
        return 2.2;
    }
    throw new TypeError("未定义的点族 " + x.name);
  }
  var hasFamily = (x) => x.kind === "point" || x.kind === "indexed";
  function higherFixed(x, level) {
    if (hasFamily(x)) return family(x) > level;
    return x.kind === "projection" && normalRank(x).tag > pointTag(level);
  }
  function point(level, index2 = one) {
    if (isZero(index2)) return zero;
    if (isOne(index2)) return first(level);
    if (higherFixed(index2, level)) return index2;
    return { kind: "point", level, index: index2 };
  }
  var boundary2 = (s, level) => point(level, successor(s));
  function indexed(name2, index2 = one) {
    if (isZero(index2)) return zero;
    if (name2 === "Π" && isOmega(index2)) return project(alpha, point(2, natural(2)));
    const out = { kind: "indexed", name: name2, index: index2 };
    if (hasFamily(index2) && family(index2) > family(out)) return index2;
    return out;
  }
  var selfAt = (s) => raw(s, s);
  function selfStart(x) {
    if (x.kind === "projection" && same(x.subscript, x.argument)) return origin(x.subscript);
  }
  var named = (x, name2) => x.kind === "indexed" && x.name === name2;
  var originCache = /* @__PURE__ */ new WeakMap();
  function origin(s) {
    const known = originCache.get(s);
    if (known) return known;
    let result;
    if (s.kind === "point") {
      if (isOne(s.index)) result = s.level === 1 ? one : first(s.level - 1);
      else if (isSuccessor(s.index)) {
        const prev = point(s.level, predecessor(s.index));
        result = s.level === 1 ? prev : boundary2(prev, s.level - 1);
      } else result = origin(first(s.level));
    } else if (s.kind === "indexed" && family(s) > 1) {
      const level = Math.floor(family(s));
      const prev = isSuccessor(s.index) ? predecessor(s.index) : zero;
      result = higherFixed(prev, level) ? boundary2(prev, level) : first(level);
    } else if (s.kind === "projection") result = origin(s.subscript);
    else throw new SyntaxError("ψ 的下标须为投影点");
    originCache.set(s, result);
    return result;
  }
  function coordinate(p, level) {
    return p.kind === "point" && p.level === level ? p.index : compare(p, first(level)) < 0 ? zero : p;
  }
  function comparisonArgument({ subscript: s, argument: t }) {
    if (t.kind === "point" && s.kind === "point" && t.level === s.level && isSuccessor(t.index) && compare(t, s) > 0) return selfAt(t);
    return t;
  }
  var cuts = /* @__PURE__ */ new WeakMap();
  function innerCut(x) {
    if (cuts.has(x)) return cuts.get(x);
    let item = x;
    const enclosing = [];
    while (!cuts.has(item)) {
      const s = item.subscript, outer = baseOf(unit(leading(item.argument)));
      if (s.kind !== "point" || outer.kind !== "projection" || outer.subscript.kind !== "point" || outer.subscript.level !== s.level + 1 || !same(origin(outer.subscript), s)) break;
      enclosing.push(item);
      item = outer;
    }
    let cut2 = cuts.get(item);
    if (cut2 === void 0) cuts.set(item, null);
    while (enclosing.length) {
      const parent = enclosing.pop();
      cut2 = cut2 ? raw(item.subscript, cut2) : findCut(parent.subscript, item);
      cuts.set(parent, cut2 ?? null);
      item = parent;
    }
    return cut2;
  }
  function findCut(s, outer) {
    const inner = outer.subscript, a = outer.argument;
    const head = baseOf(unit(leading(a)));
    if (head.kind !== "projection" && !(head.kind === "point" && compare(a, times(head, inner)) > 0)) return;
    const edge3 = boundary2(inner, s.level);
    if (compare(a, edge3) >= 0 || compare(a, selfAt(boundary2(inner, 1))) < 0) return;
    const b = head.kind === "projection" && baseOf(unit(leading(head.argument)));
    const shift = b && same(head.subscript, edge3) && b.kind === "point" && b.level === s.level && compare(b, edge3) > 0 ? difference(inner, b.index) : one;
    const cut2 = point(s.level, add(s.index, one, shift));
    return comparisonArgument({ subscript: s, argument: cut2 });
  }
  function mapArithmetic(t, replace) {
    if (t.kind === "multiple") {
      const u = mapArithmetic(t.unit, replace);
      return u === t.unit ? t : multiple(u, coefficient(t));
    }
    if (t.kind === "sum") {
      let xs;
      for (let i = 0; i < t.terms.length; i++) {
        const x = t.terms[i], y = mapArithmetic(x, replace);
        if (!xs && x !== y) xs = t.terms.slice(0, i);
        if (xs) append(xs, y);
      }
      return xs ? join(xs) : t;
    }
    if (t.kind === "power") {
      let e = t, height = 0;
      while (e.kind === "power") {
        e = e.exponent;
        height++;
      }
      let u = mapArithmetic(e, replace);
      if (u === e) return t;
      while (height--) u = omegaPower(u);
      return u;
    }
    return replace(t);
  }
  function changeBound(t, from, to) {
    return mapArithmetic(t, (x) => same(x, from) ? to : x);
  }
  var minimalTicket = { body: empty };
  function relativeArgument(body2, origin2) {
    const shifted2 = /* @__PURE__ */ new Map(), stack = [body2];
    const read = (node) => shifted2.get(node) ?? node;
    function push(node) {
      if (node && !shifted2.has(node) && (node.top >= pointTag(2) || node.last >= pointTag(1))) stack.push(node);
    }
    while (stack.length) {
      const node = stack.at(-1);
      if (shifted2.has(node)) {
        stack.pop();
        continue;
      }
      const k = node.frame, size = stack.length;
      for (const arg of node.args) push(arg);
      if (k && k !== minimalTicket) {
        push(k.label);
        push(k.lower);
        push(k.limit);
        if (!k.original) push(k.body);
        push(k.rest?.body);
      }
      if (stack.length > size) continue;
      stack.pop();
      const index2 = node.args[0];
      const args = node.args.map(read);
      if (node.tag === pointTag(2) && (index2 === numberRank || index2?.tag === 1 && index2.args[0] === numberRank && index2.args[1] === empty)) {
        const n = index2 === numberRank ? 1n : index2.coefficient;
        args[0] = n < origin2 ? sumRank(empty, n) : sumRank(numberRank, n - origin2 + 1n);
      }
      let frame = k;
      if (k?.label) {
        const label = read(k.label), lower2 = read(k.lower), side = read(k.rest?.body);
        const inside = k.original ? k.body : read(k.body);
        if (label !== k.label || lower2 !== k.lower || inside !== k.body || side !== k.rest?.body) {
          const rest2 = k.rest && makeFrame(side, label, k.band, k.above, void 0, true);
          frame = makeFrame(inside, label, k.band, k.above, rest2);
          frame.lower = lower2;
          frame.position = k.position;
          frame.limit = read(k.limit);
          frame.original = k.original;
        }
      } else if (k && k !== minimalTicket && read(k.body) !== k.body) frame = collapse(read(k.body));
      let value = node;
      if (frame !== k || args.some((x, i) => x !== node.args[i])) {
        value = rankNode(node.tag, args, frame, node.coefficient);
        if (node.before) value.before = true;
      }
      shifted2.set(node, value);
    }
    return read(body2);
  }
  function projectionRank(x) {
    const s = x.subscript;
    if (x.argument.kind === "omegaLayer") return rankNode(4, [numberRank]);
    const cut2 = innerCut(x);
    let t = cut2 ?? comparisonArgument(x);
    if (!cut2 && t.kind === "sum" && t.terms.length === 2 && same(t.terms[1], s)) {
      const head = t.terms[0];
      const folded = comparisonArgument({ subscript: s, argument: head });
      if (head !== folded) t = add(folded, s);
    }
    const start = origin(s);
    const profile = { start, tag: 3 };
    if (s.kind === "point" && s.level > 1)
      readFrom(s, start, t, profile);
    const { tag, start: current } = profile;
    const args = [normalRank(current)];
    if (profile.fixed || same(t, s)) return rankNode(tag, args, minimalTicket);
    const regular4 = isOne(current) ? Omega : current.kind === "point" && current.level === 1 ? point(1, successor(current.index)) : boundary2(current, 1);
    let change = !same(regular4, s);
    if (change) mapArithmetic(t, (u) => {
      if (!same(s, u) && compare(u, regular4) >= 0) change = false;
      return u;
    });
    const limit = normalRank(change ? regular4 : s);
    let rest2 = cut2 ? normalRank(x.argument) : void 0;
    let position2 = 0;
    let body2 = change ? changeBound(t, s, regular4) : t;
    if (s.kind === "point") body2 = mapArithmetic(body2, (a) => {
      if (a.kind !== "projection" || a.subscript.kind !== "point") return a;
      const u = baseOf(unit(leading(a.argument)));
      if (u.kind !== "projection") return a;
      let next2;
      if (isSecondBoundary(s, a.subscript)) {
        next2 = advancePoint(s);
        if (!same(u.subscript, next2)) return a;
      } else {
        if (s.level !== a.subscript.level || !same(origin(a.subscript), s) || !alignedPoint(a.subscript, u.subscript)) return a;
        next2 = u.subscript;
        const prev = point(next2.level, predecessor(next2.index));
        if (!isSecondBoundary(prev, a.subscript)) return a;
      }
      rest2 = normalRank(t);
      const relative3 = compare(comparisonArgument(u), secondBoundary(next2));
      if (relative3 === 0 && u === a.argument) position2 = 1;
      if (relative3 > 0 || relative3 === 0 && u !== a.argument) {
        position2 = 2;
        return a.subscript;
      }
      return { kind: "cut", point: a.subscript };
    });
    const ordinary2 = tag === 3 && (s.kind !== "point" || isOne(s.index) || !same(start, current));
    const scope2 = ordinary2 || change ? regular4 : s;
    const local = s.level === 1 && start.level === 2 && start.index.kind === "number" && !isOne(start.index);
    const step = collapse(normalRank(body2), limit, rest2, scope2, tag, local ? start : void 0);
    step.position = position2;
    return rankNode(tag, args, step);
  }
  var rawRanks = /* @__PURE__ */ new WeakMap();
  function rawRank(x) {
    if (rawRanks.has(x)) return rawRanks.get(x);
    let out;
    if (x.kind === "projection") {
      const s = x.subscript, start = origin(s);
      const regular4 = isOne(start) ? Omega : start.kind === "point" && start.level === 1 ? point(1, successor(start.index)) : boundary2(start, 1);
      const t = comparisonArgument(x);
      const a = same(regular4, s) ? t : changeBound(t, s, regular4);
      out = rankNode(3, [rawRank(start)], same(s, t) ? minimalTicket : collapse(rawRank(a)));
    } else if (x.kind === "power") out = rankNode(2, [rawRank(x.exponent)]);
    else if (x.kind === "sum" || x.kind === "multiple") {
      out = empty;
      const list = terms(x);
      for (let i = list.length - 1; i >= 0; i--) out = sumRank(rawRank(unit(list[i])), coefficient(list[i]), out);
    } else if (x.kind === "point") out = rankNode(pointTag(x.level), [rawRank(x.index)]);
    else if (x.kind === "indexed") out = rankNode(4 + family(x), [rawRank(x.index)]);
    else out = normalRank(x);
    rawRanks.set(x, out);
    return out;
  }
  var firstInaccessible = (t) => named(t, "I") && isOne(t.index);
  function inherit(s, t) {
    if (s.kind !== "point") return t;
    const start = selfStart(t);
    if (start) {
      if (s.level === 1 && compare(start, s) >= 0) {
        if (start.kind === "point" && start.level === 1) return point(1, successor(start.index));
        if (higherFixed(start, 1)) return boundary2(start, 1);
      }
      if (s.level > 1 && start.kind === "point" && start.level === s.level - 1 && isSuccessor(start.index)) {
        const previous = predecessor(start.index);
        if (previous.kind === "point" && previous.level === s.level && compare(previous, s) >= 0)
          return point(s.level, successor(previous.index));
      }
    }
    if (same(s, Omega) && firstInaccessible(unit(t))) return indexed("OFP", natural(coefficient(t)));
    if (same(s, Omega) && t.kind === "power" && isSuccessor(t.exponent) && firstInaccessible(predecessor(t.exponent))) return indexed("OFP", omega);
    if (same(s, Omega) && named(t, "M") && isOne(t.index))
      return project(alpha, power(boundary2(alpha, 1), alpha));
    if (t.kind !== "projection" || t.subscript.kind !== "point") return t;
    const inner = t.subscript, a = t.argument;
    if (inner.level !== s.level + 1 || !same(origin(inner), s)) return t;
    const folded = selfStart(a);
    if (folded && same(folded, inner))
      return point(s.level, add(s.index, natural(2)));
    const edge3 = boundary2(inner, s.level);
    if (a.kind === "projection" && same(a.subscript, edge3)) {
      const b = a.argument;
      if (b.kind === "point" && b.level === s.level && compare(b, edge3) > 0) {
        const shift = difference(inner, b.index);
        return point(s.level, add(s.index, one, shift));
      }
    }
    if (!isOne(inner.index)) return t;
    if (same(unit(tail(a)), edge3)) {
      const { quotient } = divide(a, edge3);
      return project(inner, add(times(edge3, predecessor(quotient)), inner));
    }
    const end = replaceFactor(a, edge3, inner);
    if (end) return project(inner, end);
    if (a.kind === "power") {
      const { quotient, rest: rest2 } = divide(log(a), edge3);
      if (isZero(rest2)) {
        const exponent2 = same(quotient, edge3) ? inner : replaceFactor(quotient, edge3, inner);
        if (exponent2) return project(inner, power(edge3, exponent2));
      }
    }
    return t;
  }
  function replaceFactor(a, edge3, inner) {
    if (a.kind !== "power") return;
    const { quotient, rest: rest2 } = divide(log(a), edge3);
    if (isZero(rest2) && isSuccessor(quotient) && !isOne(quotient))
      return times(power(edge3, predecessor(quotient)), inner);
  }
  function alignedPoint(s, x) {
    return x.kind === "point" && x.level === s.level + 1 && isSuccessor(x.index) && same(origin(x), origin(s));
  }
  function lowerBoundary(s, t) {
    if (s.kind !== "point") return t;
    const p = baseOf(unit(leading(t)));
    if (p.kind !== "point" || p.level > s.level || !isSuccessor(p.index)) return t;
    const higher2 = predecessor(p.index);
    if (higher2.kind !== "point" || !isSuccessor(higher2.index)) return t;
    const aligned = p.level === s.level;
    if (aligned) {
      if (!alignedPoint(s, higher2)) return t;
    } else if (higher2.level !== s.level || compare(higher2, s) <= 0) return t;
    const { quotient, rest: rest2 } = divide(t, p);
    if (compare(quotient, higher2) >= 0 || compare(rest2, higher2) >= 0) return t;
    const factor2 = aligned ? advancePoint(s) : project(higher2, p);
    return add(times(factor2, quotient), rest2);
  }
  function enumerate(s, start, level, t, profile) {
    const edge3 = boundary2(s, level);
    if (compare(t, edge3) < 0) return;
    const { quotient, rest: rest2 } = divide(t, edge3);
    if (compare(quotient, s) < 0) {
      const result2 = point(level, add(coordinate(start, level), quotient));
      return readFrom(s, result2, rest2, profile);
    }
    if (profile) profile.tag = pointTag(level, true);
    if (level > 2) {
      if (profile && same(quotient, s) && isZero(rest2)) profile.fixed = true;
      return;
    }
    const fixed2 = level === 1 ? "OFP" : "αfp";
    let name2 = fixed2, step = times(edge3, s);
    if (level === 1 && compare(t, power(edge3, natural(2))) >= 0) {
      const tower = power(edge3, edge3);
      name2 = compare(t, tower) >= 0 ? "M" : "I";
      step = name2 === "M" ? tower : power(edge3, natural(2));
    }
    if (profile && level === 1) profile.tag = name2 === "I" ? 5.48 : name2 === "OFP" ? 5.3 : 5.8;
    const part = divide(t, step);
    if (compare(part.quotient, s) >= 0 || compare(part.rest, step) >= 0) return;
    const base2 = named(start, name2) ? start.index : start.kind === "point" && start.level === level && isSuccessor(start.index) ? predecessor(start.index) : higherFixed(start, level) ? start : zero;
    const result = indexed(name2, add(base2, part.quotient));
    return readFrom(s, result, part.rest, profile);
  }
  function readFrom(s, start, t, profile) {
    if (profile) {
      profile.start = start;
      profile.tag = 3;
    }
    if (isZero(t)) return start;
    if (compare(t, s) < 0) return times(start, omegaPower(t));
    if (s.kind === "point" && s.level >= 2) {
      const top = s.level - 1;
      if (compare(t, boundary2(s, top)) >= 0) return enumerate(s, start, top, t, profile);
      if (top > 1 && compare(t, boundary2(s, 1)) >= 0) {
        let lo = 1, hi = top - 1;
        while (lo < hi) {
          const mid = lo + Math.ceil((hi - lo) / 2);
          if (compare(t, boundary2(s, mid)) >= 0) lo = mid;
          else hi = mid - 1;
        }
        return enumerate(s, start, lo, t, profile);
      }
    }
    if (same(t, s) && !same(start, origin(s))) {
      if (start.kind === "point" && start.level === 1)
        return selfAt(point(1, successor(start.index)));
      if (higherFixed(start, 1)) return selfAt(boundary2(start, 1));
    }
  }
  function readAlternating(s, t) {
    return mapArithmetic(t, (x) => {
      if (alignedPoint(s, x)) return s;
      const inner = x.subscript;
      if (x.kind !== "projection" || inner.kind !== "point" || s.level >= inner.level) return x;
      const value = mapArithmetic(x.argument, (a) => {
        if (a.kind === "projection" && isSecondBoundary(inner, a.subscript) && a.argument.kind === "projection" && same(a.argument.subscript, advancePoint(inner)) && isSecondBoundary(a.argument.subscript, a.argument.argument)) return a.subscript;
        return a;
      });
      return value === x.argument ? x : project(inner, value);
    });
  }
  function memoizePair(apply2) {
    const values = /* @__PURE__ */ new WeakMap();
    return (x, y) => {
      let byRight = values.get(x);
      if (!byRight) values.set(x, byRight = /* @__PURE__ */ new WeakMap());
      const known = byRight.get(y);
      if (known) return known;
      const result = apply2(x, y);
      byRight.set(y, result);
      return result;
    };
  }
  var project = memoizePair(projectValue);
  function projectValue(s, t) {
    if (s.kind === "point") t = readAlternating(s, t);
    const start = origin(s);
    if (isZero(t)) return start;
    if (firstInaccessible(s)) {
      if (compare(t, s) < 0) return point(1, add(one, t));
      if (same(t, power(s, natural(2)))) return project(alpha, times(boundary2(alpha, 1), power(alpha, natural(2))));
      const { quotient, rest: rest2 } = divide(t, s);
      if (compare(quotient, s) < 0)
        return project(alpha, times(boundary2(alpha, 1), add(times(alpha, quotient), rest2)));
    }
    if (same(s, Omega) && t.kind === "power" && isSuccessor(t.exponent)) {
      const folded = selfStart(predecessor(t.exponent));
      if (folded && same(folded, Omega)) return times(project(s, point(1, natural(2))), omega);
    }
    if (compare(t, s) < 0) return times(start, omegaPower(t));
    const split3 = terms(t);
    let i = split3.length;
    while (i && compare(split3[i - 1], s) < 0) i--;
    if (i < split3.length)
      return times(project(s, join(split3.slice(0, i))), omegaPower(join(split3.slice(i))));
    const argument = lowerBoundary(s, inherit(s, t));
    return readFrom(s, start, argument) ?? raw(s, argument);
  }
  var highest = /* @__PURE__ */ new WeakMap();
  function baseOf(x) {
    const chain = [];
    while (x.kind === "power" && !highest.has(x)) {
      chain.push(x);
      const e = x.exponent;
      x = unit(e.kind === "sum" ? e.terms[0] : e);
    }
    const result = highest.get(x) ?? (isOne(x) ? omega : x);
    for (const t of chain) highest.set(t, result);
    return result;
  }
  var sequence = (at3, alternate) => ({ at: at3, alternate });
  var hole = (bound, plug2 = (x) => x) => ({ bound, plug: plug2 });
  function mapSequence(seq, f) {
    return seq.bound ? hole(seq.bound, (x) => f(seq.plug(x))) : sequence((n) => f(seq.at(n)), seq.alternate && ((n) => f(seq.alternate(n))));
  }
  function iterate(seed, step) {
    let last2 = seed, index2 = 0;
    return sequence((n) => {
      if (n < index2) {
        index2 = 0;
        last2 = seed;
      }
      while (index2 < n) {
        last2 = step(last2);
        index2++;
      }
      return last2;
    });
  }
  function diagonal2(n) {
    if (!n) return one;
    let x = point(n, omega);
    for (let k = n; k >= 1; k--) x = project(first(k), x);
    return x;
  }
  function pointSequence(x) {
    if (isOmega(x.index)) return sequence((n) => point(x.level, natural(n)));
    if (isLimit(x.index)) return mapSequence(decompose(x.index), (i) => point(x.level, i));
    return hole(x);
  }
  function powerSequence(x, self2) {
    const bases = [];
    while (!isOmega(x)) {
      const base2 = baseOf(x);
      let exponent2 = x.exponent;
      if (!isOmega(base2)) {
        const { quotient, rest: rest2 } = divide(exponent2, base2);
        if (!isZero(rest2)) break;
        exponent2 = quotient;
      }
      if (exponent2.kind !== "power" || self2 && same(exponent2, self2)) break;
      bases.push(base2);
      x = exponent2;
    }
    const seq = powerTail(x, self2);
    if (!bases.length) return seq;
    return mapSequence(seq, (y) => {
      for (let i = bases.length - 1; i >= 0; i--) y = power(bases[i], y);
      return y;
    });
  }
  function powerTail(x, self2) {
    if (isOmega(x)) return sequence((n) => natural(n + 1));
    const base2 = baseOf(x);
    let exponent2 = x.exponent;
    if (!isOmega(base2)) {
      const { quotient, rest: rest2 } = divide(exponent2, base2);
      if (!isZero(rest2)) {
        const left = power(base2, quotient);
        return mapSequence(decompose(omegaPower(rest2), self2), (y) => times(left, y));
      }
      exponent2 = quotient;
    }
    if (isLimit(exponent2)) return mapSequence(decompose(exponent2, self2), (i) => power(base2, i));
    const prefix = power(base2, predecessor(exponent2));
    if (isOmega(base2)) {
      const at3 = (n) => times(prefix, natural(n + 1));
      return sequence(at3, (n) => successor(at3(n)));
    }
    return mapSequence(decompose(base2, self2), (i) => times(prefix, i));
  }
  function indexedSequence(x) {
    const { name: name2, index: index2 } = x;
    if (isLimit(index2)) return mapSequence(decompose(index2), (i) => indexed(name2, i));
    const prev = isSuccessor(index2) ? predecessor(index2) : zero;
    const level = name2 === "αfp" ? 2 : 1;
    let initial3 = first(level);
    if (!isZero(prev)) {
      const prior = indexed(name2, prev);
      initial3 = prior === prev ? boundary2(prev, level) : successor(prior);
    }
    if (name2 === "I") return iterate(initial3, (y) => indexed("OFP", y));
    if (name2 === "M" || name2 === "IFP") return iterate(initial3, (y) => indexed("I", y));
    if (name2 === "MFP") return iterate(initial3, (y) => indexed("M", y));
    return iterate(initial3, (y) => point(level, y));
  }
  function projectionSequence(x) {
    const outer = [];
    while (x.argument.kind === "projection" && x.subscript.kind === "point" && isSuccessor(x.subscript.index)) {
      outer.push(x);
      x = x.argument;
    }
    let seq = innerSequence(x);
    while (seq.bound && outer.length) {
      const parent = outer.pop();
      seq = bind(parent.subscript, parent.argument, seq);
    }
    if (!outer.length) return seq;
    return mapSequence(seq, (y) => {
      for (let i = outer.length - 1; i >= 0; i--) y = project(outer[i].subscript, y);
      return y;
    });
  }
  function innerSequence(x) {
    const { subscript: s, argument: t } = x;
    if (t.kind === "omegaLayer") return sequence(diagonal2);
    const inner = decompose(t, s.kind === "point" && isSuccessor(s.index) ? void 0 : s);
    return bind(s, t, inner);
  }
  function secondBoundary(s) {
    return point(s.level - 1, add(s, natural(2)));
  }
  function isSecondBoundary(s, t) {
    return s.kind === "point" && t.kind === "point" && t.level + 1 === s.level && isSuccessor(s.index) && t.index.kind === "sum" && same(t.index, add(s, natural(2)));
  }
  function advancePoint(s, n = 1) {
    return n ? point(s.level, add(s.index, natural(n))) : s;
  }
  function alternatingArgument(s, n) {
    let next2 = advancePoint(s, n);
    let value = boundary2(next2, s.level - 1);
    for (let i = n; i > 0; i--) {
      const current = advancePoint(s, i - 1);
      value = project(secondBoundary(current), project(next2, value));
      next2 = current;
    }
    return value;
  }
  function selfPowers(point3) {
    const start = project(point3, point3);
    return iterate(start, (y) => times(start, omegaPower(y)));
  }
  function bind(s, t, inner) {
    if (!inner.bound || compare(inner.bound, s) < 0) return mapSequence(inner, (y) => project(s, y));
    const { bound, plug: plug2 } = inner;
    const apply2 = (y) => project(s, plug2(y));
    if (same(bound, s)) {
      const seed = same(t, power(s, natural(2))) ? one : same(t, power(s, s)) ? natural(2) : zero;
      const normal = iterate(apply2(seed), apply2);
      const alternate = iterate(apply2(isZero(seed) ? one : omega), apply2);
      return sequence(normal.at, alternate.at);
    }
    if (s.kind === "point" && bound.kind === "point" && bound.level < s.level && !same(bound, boundary2(s, bound.level))) {
      if (isSecondBoundary(s, bound))
        return sequence((n) => apply2(alternatingArgument(s, n)));
      if (same(t, bound)) return mapSequence(selfPowers(bound), apply2);
    }
    if (s.kind === "point" && bound.kind === "point" && bound.level === s.level && t.kind === "power") {
      const left = baseOf(t);
      if (left.kind === "point" && left.level < bound.level && same(left, boundary2(bound, left.level)) && same(t, times(left, bound))) {
        const powers2 = selfPowers(left);
        return sequence((n) => project(s, n ? times(powers2.at(n - 1), bound) : project(bound, t)));
      }
    }
    const inside = iterate(origin(bound), (y) => {
      const value = plug2(y);
      if (value.kind === "projection" && compare(value.subscript, bound) > 0 && same(origin(bound), origin(value.subscript)) && compare(value, bound) >= 0)
        return project(bound, value.argument);
      return project(bound, value);
    });
    return mapSequence(inside, apply2);
  }
  var sequences = /* @__PURE__ */ new WeakMap();
  function decompose(x, self2) {
    if (self2 && same(x, self2)) return hole(self2);
    const known = !self2 && sequences.get(x);
    if (known) return known;
    let seq;
    if (isZero(x)) seq = sequence(() => zero);
    else if (isSuccessor(x)) {
      const pred = predecessor(x);
      seq = sequence(() => pred);
    } else switch (x.kind) {
      case "sum": {
        const prefix = join(x.terms.slice(0, -1));
        seq = mapSequence(decompose(tail(x), self2), (y) => add(prefix, y));
        break;
      }
      case "multiple": {
        const prefix = multiple(x.unit, coefficient(x) - 1n);
        seq = mapSequence(decompose(x.unit, self2), (y) => add(prefix, y));
        break;
      }
      case "power":
        seq = powerSequence(x, self2);
        break;
      case "point":
        seq = pointSequence(x);
        break;
      case "indexed":
        seq = indexedSequence(x);
        break;
      case "projection":
        seq = projectionSequence(x);
        break;
      default:
        throw new TypeError("此项缺少基本列 " + x.kind);
    }
    if (!self2) sequences.set(x, seq);
    return seq;
  }
  function fundamental(x, n, variant = "normal") {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError("基本列下标须为非负安全整数");
    const seq = decompose(x);
    if (!seq.bound) {
      if (variant === "alter" && isLimit(x)) {
        if (seq.alternate) return seq.alternate(n);
        const shift = x.kind !== "projection" || x.argument.kind === "point" || x.argument.kind === "omegaLayer";
        return seq.at(shift ? n + 1 : n);
      }
      if (variant === "short" && n > 0 && seq.alternate) {
        const middle = seq.alternate(0);
        if (compare(seq.at(0), middle) < 0 && compare(middle, seq.at(1)) < 0)
          return n === 1 ? middle : seq.at(n - 1);
      }
      return seq.at(n);
    }
    const { bound, plug: plug2 } = seq;
    return plug2(iterate(origin(bound), (y) => project(bound, y)).at(n));
  }

  // ../src/Binding.mjs
  function anchor(s) {
    return s.index.kind === "sum" ? s.index.terms[0] : void 0;
  }
  function offset(s) {
    return s.index.kind === "sum" ? s.index.terms[1] : s.index;
  }
  function comparePoints(a, b) {
    if (a === b) return 0;
    const left = [], right = [];
    for (let x = a; x; x = anchor(x)) left.push(x);
    for (let x = b; x; x = anchor(x)) right.push(x);
    while (left.length && right.length) {
      const x = left.pop(), y = right.pop();
      if (x === y) continue;
      if (x.level !== y.level) return x.level < y.level ? -1 : 1;
      const u = offset(x).value, v = offset(y).value;
      if (u !== v) return BigInt(u) < BigInt(v) ? -1 : 1;
    }
    return Math.sign(left.length - right.length);
  }
  function scopeBelow(node, point3, compare5 = comparePoints, field = "point") {
    if (!node || compare5(node[field], point3) < 0) return node;
    let path;
    for (; ; ) {
      if (node.jump && compare5(node.jump[field], point3) >= 0) node = node.jump;
      const next2 = node.scope;
      if (!next2 || compare5(next2[field], point3) < 0) {
        if (path) for (const step of path) step.jump = node;
        return next2;
      }
      (path ??= []).push(node);
      node = next2;
    }
  }
  var successors = /* @__PURE__ */ new WeakMap();
  function indexedPoint(level, head, n) {
    return { kind: "point", level, index: head ? join([head, n]) : n };
  }
  function after(s, level) {
    if (!Number.isSafeInteger(level) || level < 1 || level > s.level + 1)
      throw new RangeError("投影只能向上进入相邻的点族");
    let choices = successors.get(s);
    if (!choices) successors.set(s, choices = /* @__PURE__ */ new Map());
    if (choices.has(level)) return choices.get(level);
    let x;
    if (level === s.level + 1) x = anchor(s) ? after(anchor(s), level) : first(level);
    else if (level === s.level) x = indexedPoint(level, anchor(s), natural(BigInt(offset(s).value) + 1n));
    else if (level === s.level - 1) x = indexedPoint(level, s, natural(2));
    else x = indexedPoint(level, indexedPoint(s.level - 1, s, one), one);
    choices.set(level, x);
    return x;
  }
  var name = (t) => isOne(t) ? Omega : t.subscript;
  var body = (t) => isOne(t) ? zero : t.argument;
  var atStart = (s) => s.kind === "point" && s.level === 1 && isOne(s.index);
  function apply(s, a = zero) {
    return isZero(a) && atStart(s) ? one : { kind: "projected", subscript: s, argument: a };
  }
  function diagonal3(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError("层数须为非负安全整数");
    let x = zero;
    for (let k = n + 1; k >= 1; k--) x = apply(first(k), x);
    return x;
  }
  function isTop(x) {
    return x === upper || x.kind === "projection" && x.argument.kind === "omegaLayer";
  }
  function compare2(a, b) {
    if (a === b) return 0;
    if (isTop(a)) return isTop(b) ? 0 : 1;
    if (isTop(b)) return -1;
    const todo = [{ a, b }];
    while (todo.length) {
      const job = todo.pop();
      if (typeof job === "number") return job;
      if (job.a === job.b) continue;
      const xs = terms(job.a), ys = terms(job.b);
      if (xs.length !== ys.length) todo.push(xs.length < ys.length ? -1 : 1);
      for (let i = Math.min(xs.length, ys.length) - 1; i >= 0; i--) {
        const x = xs[i], y = ys[i];
        if (x === y) continue;
        const l = coefficient(x), r = coefficient(y);
        if (l !== r) todo.push(l < r ? -1 : 1);
        const u = unit(x), v = unit(y);
        if (u === v) continue;
        const order = comparePoints(name(u), name(v));
        if (order) todo.push(order);
        else todo.push({ a: body(u), b: body(v) });
      }
    }
    return 0;
  }
  function append2(parts2, term) {
    if (isZero(term)) return;
    const last2 = parts2.at(-1);
    if (last2 && !compare2(unit(last2), unit(term)))
      parts2[parts2.length - 1] = multiple(unit(last2), coefficient(last2) + coefficient(term));
    else parts2.push(term);
  }
  function sum(xs) {
    const out = [];
    for (const v of xs) for (const t of terms(v)) append2(out, t);
    return join(out);
  }
  function isLimit2(x) {
    return !isZero(x) && (isTop(x) || terms(x).at(-1).kind !== "number");
  }
  function exceptLast(xs) {
    const t = xs.at(-1), n = coefficient(t);
    const prefix = xs.slice(0, -1);
    if (n > 1n) prefix.push(multiple(unit(t), n - 1n));
    return join(prefix);
  }
  function spine(x) {
    const path = [];
    while (!isZero(x)) {
      const parts2 = terms(x), last2 = unit(parts2.at(-1));
      path.push({ before: exceptLast(parts2), point: name(last2) });
      x = body(last2);
    }
    return path;
  }
  function outside(path, i) {
    let j = i - 1;
    while (j >= 0 && comparePoints(path[j].point, path[i].point) >= 0) j--;
    return j;
  }
  function enclose(path, inner, from = 0, to = path.length - 1) {
    for (let i = to; i >= from; i--) {
      const t = path[i];
      inner = sum([t.before, apply(t.point, inner)]);
    }
    return inner;
  }
  function enter(scope2, s) {
    while (scope2 && comparePoints(scope2.point, s) >= 0) scope2 = scope2.outer;
    if (!scope2) return;
    return { point: s, image: after(scope2.image, s.level), outer: scope2 };
  }
  function rebind(x, scope2) {
    if (isZero(x)) return x;
    const jobs = [{ scope: scope2, rest: terms(x), at: 0, out: [] }];
    for (; ; ) {
      const job = jobs.at(-1);
      if (job.at === job.rest.length) {
        const value = join(job.out);
        jobs.pop();
        if (!jobs.length) return value;
        append2(jobs.at(-1).out, multiple(apply(job.scope.image, value), job.copies));
        continue;
      }
      const t = job.rest[job.at++], u = unit(t), local = enter(job.scope, name(u));
      if (!local) append2(job.out, t);
      else if (isZero(body(u))) append2(job.out, multiple(apply(local.image), coefficient(t)));
      else jobs.push({ scope: local, rest: terms(body(u)), at: 0, out: [], copies: coefficient(t) });
    }
  }
  function template(path, root2, source2, point3) {
    const out = [{ point: point3, before: zero }];
    let scope2 = { point: path[root2].point, image: point3 };
    let next2 = source2 === root2 ? point3 : void 0;
    for (let i = root2 + 1; i < path.length; i++) {
      const t = path[i], before = rebind(t.before, scope2);
      if (i === path.length - 1) out.push({ before });
      else {
        scope2 = enter(scope2, t.point);
        if (!scope2) throw new Error("最右侧投影离开了应当重绑的作用域");
        if (i === source2) next2 = scope2.image;
        out.push({ point: scope2.image, before });
      }
    }
    return { out, next: next2 };
  }
  function plug(t, inner) {
    return enclose(t, sum([t.at(-1).before, inner]), 0, t.length - 2);
  }
  function fundamental2(x, n, variant = "normal") {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError("基本列下标须为非负安全整数");
    if (isTop(x)) return diagonal3(variant === "alter" ? n + 1 : n);
    if (isZero(x)) return x;
    const path = spine(x), i = path.length - 1, end = path[i];
    if (!i) return end.before;
    let extra = variant === "alter";
    const short = variant === "short" && n > 0;
    if (!n && !extra) return plug(path, zero);
    if (atStart(end.point)) {
      const parent = path[i - 1];
      if (short && !isZero(end.before)) {
        extra = n === 1;
        n--;
      }
      const copies = multiple(apply(parent.point, end.before), BigInt(n) + 1n);
      const last2 = extra ? apply(parent.point) : zero;
      return enclose(path, sum([parent.before, copies, last2]), 0, i - 2);
    }
    const source2 = outside(path, i);
    if (source2 < 0) throw new RangeError("末项引用的投影点在作用域外");
    let root2 = source2;
    if (end.point.level > 1) {
      while (root2 >= 0 && path[root2].point.level >= end.point.level) root2 = outside(path, root2);
      if (root2 < 0) throw new RangeError("找不到相邻低一族的外层投影");
    }
    if (short && (i > root2 + 1 || !isZero(end.before))) {
      extra = n === 1;
      n--;
    }
    let value = zero;
    if (end.point.level === 1) {
      if (extra) value = apply(path[root2].point);
      const t = path.slice(source2);
      t[0] = { point: t[0].point, before: zero };
      for (let j = 0; j < n; j++) value = plug(t, value);
    } else {
      const copies = [];
      let current = path[source2].point;
      for (let j = 0; j < n; j++) {
        const t = template(path, root2, source2, after(current, path[root2].point.level));
        copies.push(t.out);
        current = t.next;
      }
      if (extra) value = apply(after(current, path[root2].point.level));
      while (copies.length) value = plug(copies.pop(), value);
    }
    return plug(path, value);
  }

  // ../src/Spelling.mjs
  var sizes = /* @__PURE__ */ new WeakMap();
  var sourceSize = (t) => sizes.get(t) ?? 0;
  function withSourceSize(t, n) {
    if (!n || n <= sourceSize(t) || t.kind === "number") return t;
    sizes.set(t, n);
    if (t.kind === "multiple") withSourceSize(t.unit, n);
    if (t.kind === "sum") {
      for (const part of t.terms) {
        const root2 = unit(part), todo = [root2];
        let needed = 0;
        while (todo.length && needed <= n) {
          for (const x of terms(body(todo.pop()))) {
            const u = unit(x);
            if (x.kind === "multiple" && name(u).level > 1) needed += Number(x.value);
            if (!isZero(body(u))) todo.push(u);
          }
        }
        if (needed && needed <= n) {
          withSourceSize(root2, needed);
          n -= needed;
        }
      }
    }
    return t;
  }
  function exposedEnd(t, ends) {
    const path = [];
    while (!ends.has(t) && !isZero(body(t))) {
      path.push(t);
      t = unit(terms(body(t)).at(-1));
    }
    let point3 = ends.has(t) ? ends.get(t) : name(t);
    while (path.length) {
      t = path.pop();
      if (point3 && comparePoints(name(t), point3) < 0) point3 = void 0;
      ends.set(t, point3);
    }
    return point3;
  }
  function run(t, copies, parent, scope2, prev, next2, ends) {
    const s = name(t), marker = s.level > 1, depth = parent.depth + 1;
    const first4 = prev && !prev.marker && prev.scope && (marker && scope2 === parent && prev.scope === parent || !scope2 && isZero(body(t)) && parent.marker);
    const leaf = exposedEnd(t, ends);
    const origin2 = leaf?.level === 1 ? scopeBelow(parent, leaf) : void 0;
    if (marker && scope2 === parent && origin2 === parent) return copies;
    const inner = origin2 && depth > origin2.depth + 1;
    const last2 = origin2 && (inner ? !next2 || next2.depth <= origin2.depth + 1 : depth === origin2.depth + 1 && (marker || next2?.depth === depth && next2.marker));
    const a = [];
    if (first4) {
      a.push(1n);
      copies--;
    }
    if (last2 && copies > 1n) a.push(copies - 1n, 1n);
    else a.push(copies);
    return a;
  }
  function occurrences(term, lower2 = false, spellingLength) {
    let remaining;
    const nodes = [], stack = [{ args: terms(term), at: 0 }], ends = /* @__PURE__ */ new WeakMap();
    while (stack.length) {
      const state = stack.at(-1);
      if (state.at === state.args.length) {
        if (state.parent) state.parent.end = nodes.length;
        stack.pop();
        continue;
      }
      const t = state.args[state.at], u = unit(t), point3 = name(u);
      const parent = state.parent, depth = stack.length - 1, marker = point3.level > 1;
      const scope2 = scopeBelow(parent, point3);
      const sibling = state.args[state.at + 1];
      let next2 = sibling ? { depth, marker: name(unit(sibling)).level > 1 } : state.next;
      let copies = coefficient(t);
      if (lower2 && parent && copies > 1n) {
        if (!state.run) {
          state.run = run(u, copies, parent, scope2, nodes.at(-1), next2, ends);
          if (typeof state.run === "bigint" && spellingLength) {
            remaining ??= BigInt(spellingLength());
            remaining -= copies;
            if (remaining < 0n) throw new RangeError("逐层投影式短于展开的迭代下标");
          }
        }
        if (typeof state.run === "bigint") {
          copies = 1n;
          if (!--state.run) state.run = void 0;
        } else {
          copies = state.run.shift();
          if (!state.run.length) state.run = void 0;
        }
        if (state.run) next2 = { depth, marker };
      }
      if (!state.run) state.at++;
      const x = { point: point3, parent, scope: scope2, copies, depth, marker, i: nodes.length, end: nodes.length + 1, kids: [] };
      parent?.kids.push(x);
      nodes.push(x);
      if (!isZero(body(u))) stack.push({ args: terms(body(u)), at: 0, parent: x, next: next2 });
    }
    return nodes;
  }
  function reassemble(calls) {
    const open2 = [], roots = [];
    function close2() {
      const { point: point3, args, copies } = open2.pop();
      append2(open2.length ? open2.at(-1).args : roots, multiple(apply(point3, join(args)), copies));
    }
    for (const { point: point3, depth, copies = 1n } of calls) {
      if (depth > open2.length) throw new SyntaxError("投影式缺少外层调用");
      while (open2.length > depth) close2();
      const scope2 = scopeBelow(open2.at(-1), point3);
      const expected = scope2 ? after(scope2.point, point3.level) : Omega;
      if (comparePoints(point3, expected)) throw new SyntaxError("下标无法在当前作用域生成");
      open2.push({ point: point3, args: [], scope: scope2, copies });
    }
    while (open2.length) close2();
    return join(roots);
  }

  // Isomorphism.mjs
  function fromTree(tree) {
    const points = [], open2 = [], out = [];
    function close2() {
      const { point: point3, arguments: args } = open2.pop();
      append2(open2.length ? open2.at(-1).arguments : out, apply(point3, join(args)));
    }
    for (const node of tree) {
      while (open2.length > node.level[0]) close2();
      const s = node.q < 0 ? Omega : after(points[node.q], node.level[2] + 1);
      points.push(s);
      open2.push({ point: s, arguments: [] });
    }
    while (open2.length) close2();
    return withSourceSize(join(out), points.length);
  }
  function fromColumns(a) {
    return isBoundary(a) ? upper : fromTree(readStandard(a));
  }
  function fromBMS(input) {
    return fromColumns(parseMatrix(input));
  }
  function checkLength(x) {
    const todo = [{ x, copies: 1n }];
    let length = 0n;
    while (todo.length) {
      const job = todo.pop();
      for (const t of terms(job.x)) {
        const copies = job.copies * coefficient(t);
        length += copies;
        if (length > 0xffffffffn) throw new RangeError("还原后的列数超过 JavaScript 数组长度上限");
        const a = body(unit(t));
        if (!isZero(a)) todo.push({ x: a, copies });
      }
    }
  }
  function columnsOf(x) {
    if (isTop(x)) return boundary.map((col) => col.slice());
    let measured = false;
    const result = [], jobs = [{ args: terms(x), at: 0, depth: 0 }];
    while (jobs.length) {
      const layer = jobs.at(-1);
      if (layer.at === layer.args.length) {
        jobs.pop();
        continue;
      }
      const part = layer.args[layer.at], call3 = unit(part), point3 = name(call3);
      if (layer.remaining === void 0) {
        const count = coefficient(part);
        if (count > 1n && !measured) {
          checkLength(x);
          measured = true;
        }
        layer.remaining = Number(count);
      }
      if (!--layer.remaining) {
        layer.remaining = void 0;
        layer.at++;
      }
      const source2 = scopeBelow(layer.outer, point3);
      const height = source2 ? source2.height + 1 : 0;
      if (source2 ? comparePoints(after(source2.point, point3.level), point3) !== 0 : !atStart(point3))
        throw new SyntaxError("第 " + (result.length + 1) + " 次投影的下标不在作用域内");
      const col = [layer.depth];
      if (height || point3.level > 1) col.push(height);
      if (point3.level > 1) col.push(point3.level - 1);
      if (col.length === 1 && !layer.depth) col.pop();
      result.push(col);
      const args = terms(body(call3));
      if (args.length) jobs.push({ args, at: 0, depth: layer.depth + 1, outer: { point: point3, height, scope: source2 } });
    }
    return result;
  }

  // ../src/Typeset.mjs
  var greek = {
    ψ: "psi",
    Ω: "Omega",
    ω: "omega",
    α: "alpha",
    β: "beta",
    γ: "gamma",
    δ: "delta",
    Π: "Pi",
    σ: "sigma"
  };
  var commands = Object.fromEntries(Object.entries(greek).map(([c, name2]) => [name2, c]));
  Object.assign(commands, { cdot: "·", times: "·", left: "", right: "", quad: "", qquad: "", mathrm: "", operatorname: "" });
  var superDigits = "⁰¹²³⁴⁵⁶⁷⁸⁹";
  var subDigits = "₀₁₂₃₄₅₆₇₈₉";
  var digits = (text, alphabet) => Array.from(text, (c) => alphabet.indexOf(c)).join("");
  var expandPowers = (s) => s.replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/g, (m) => "^{" + digits(m, superDigits) + "}");
  var letters = { p: "ψ", W: "Ω", w: "ω", a: "α", b: "β", c: "γ" };
  function normalize2(input) {
    return expandPowers(input.trim().replaceAll("\\text{-P}", "-P").replace(/\\(?:,|!|;|:| )/g, "").replace(/\\([A-Za-z]+)/g, (m, k) => Object.hasOwn(commands, k) ? commands[k] : m).replace(/(?:Omega|omega|psi|alpha|beta|gamma|delta)/g, (k) => commands[k]).replace(/[\s$]/g, "").replaceAll("Ω", "Ω").replace(/[∙⋅×*]/g, "·").replaceAll("−", "-").replaceAll("（", "(").replaceAll("）", ")").replace(/[₀₁₂₃₄₅₆₇₈₉]+/g, (m) => "_{" + digits(m, subDigits) + "}").replace(/\{(OFP|AFP|IFP|MFP|fp)\}/g, "$1").replace(/αfp|afp|AFP|[pWwabc]/g, (k) => letters[k] ?? "αfp"));
  }

  // ../src/Formula.mjs
  var families = "Ωαβγδ";
  var closer = { "(": ")", "[": "]", "{": "}" };
  var digit2 = (c) => c >= "0" && c <= "9";
  var levelName = (level) => families[level - 1] ?? "(" + level + "-P)";
  var pointNames = ["αfp", "OFP", "IFP", "MFP", "I", "M", "Π"];
  function closingPositions(s) {
    const stack = [], positions = new Int32Array(s.length);
    for (let i = 0; i < s.length; i++) {
      if (closer[s[i]]) stack.push(i);
      else if (")]}".includes(s[i])) {
        const start = stack.pop();
        if (start === void 0 || closer[s[start]] !== s[i])
          throw new SyntaxError("括号不匹配（第 " + (i + 1) + " 个字符）");
        positions[start] = i;
      }
    }
    if (stack.length) throw new SyntaxError("缺少 " + closer[s[stack.at(-1)]]);
    return positions;
  }
  function parse(input, operations) {
    const collapse3 = operations?.project ?? project;
    const plus = operations?.plus ?? add, productOf = operations?.times ?? times;
    const raise = operations?.power ?? power;
    if (typeof input !== "string") throw new TypeError("需要投影式文本");
    if (/^\s*0\s+1111\s*$/.test(input) || input.trim() === "\\mathtt{0\\ 1111}") return upper;
    if (/\d\s+\d/.test(input)) throw new SyntaxError("数字之间缺少运算符");
    const s = normalize2(input);
    if (s === "ψ(ω-P)" || s === "ψ((ω-P))" || /^ψ\(ψ_?(?:S|\{S\})\(σS·ω\)\)$/.test(s)) return upper;
    if (s === "∅") return zero;
    const closing = closingPositions(s);
    let i = 0;
    const ready = operations?.sum ? /* @__PURE__ */ new Map() : void 0;
    function error(reason) {
      throw new SyntaxError(reason + "（第 " + (i + 1) + " 个字符）");
    }
    function accept(a) {
      if (!s.startsWith(a, i)) return false;
      i += a.length;
      return true;
    }
    function need(a) {
      if (!accept(a)) error("缺少 " + a);
    }
    function integer() {
      const from = i;
      while (digit2(s[i])) i++;
      if (from === i) error("缺少自然数");
      return natural(s.slice(from, i));
    }
    function group2() {
      if (ready?.has(i)) {
        const result3 = ready.get(i);
        i = closing[i] + 1;
        return result3;
      }
      const stop = closing[i], end = closer[s[i++]];
      const result2 = expression(stop);
      need(end);
      return result2;
    }
    function sub(defaultIndex, head = false) {
      if (accept("_")) return closer[s[i]] ? group2() : atom(true);
      if (digit2(s[i])) return integer();
      if (s[i] === "[" || !head && s[i] === "(") return group2();
      return defaultIndex;
    }
    function subscript() {
      let p = Omega;
      if (accept("_")) p = s[i] === "{" || s[i] === "[" ? group2() : atom(true);
      else if (s[i] !== "(" || /^\(\d+-P\)/.test(s.slice(i))) p = atom(true);
      return compare(p, Omega) < 0 ? point(1, successor(p)) : p;
    }
    function call3() {
      const p = subscript();
      if (s[i] !== "(") error("ψ 缺少左括号");
      return collapse3(p, group2());
    }
    function named2(name2, head) {
      i += name2.length;
      if (s[i] === "(" && !head) {
        i++;
        const index2 = sum3();
        if (s[i] === ",") error(name2 + " 只接受一个编号");
        need(")");
        return indexed(name2, index2);
      }
      return indexed(name2, sub(one, head));
    }
    function atom(head = false) {
      if (i === s.length) error("缺少参数");
      if (accept("ψ")) return call3();
      if (accept("ω")) return omega;
      if (accept("D")) return point(1, successor(point(2, sub(one, head))));
      const name2 = pointNames.find((key) => s.startsWith(key, i));
      if (name2) return named2(name2, head);
      if (families.includes(s[i])) return point(families.indexOf(s[i++]) + 1, sub(one, head));
      if (s[i] === "(" && digit2(s[i + 1])) {
        const m = /^\((\d+)-P\)/.exec(s.slice(i));
        if (m) {
          i += m[0].length;
          return point(Number(m[1]), sub(one, head));
        }
      }
      if (digit2(s[i])) {
        const n = integer();
        if (accept("-P")) return point(Number(n.value), sub(one, head));
        return n;
      }
      if (closer[s[i]]) return group2();
      error("无法读出投影式中的 " + s[i]);
    }
    function exponent2() {
      let x = atom();
      if (!accept("^")) return x;
      const bases = [x];
      while (true) {
        x = atom();
        if (!accept("^")) break;
        bases.push(x);
      }
      while (bases.length) x = raise(bases.pop(), x);
      return x;
    }
    function product2() {
      let x = exponent2();
      let factors;
      while (accept("·") || i < s.length && "ψΩαβγδωDΠIOM".includes(s[i])) {
        if (operations?.product) (factors ??= [x]).push(exponent2());
        else x = productOf(x, exponent2());
      }
      return factors ? operations.product(factors) : x;
    }
    function sum3() {
      const xs = [product2()];
      while (accept("+")) xs.push(product2());
      return xs.length === 1 ? xs[0] : operations?.sum ? operations.sum(xs) : plus(...xs);
    }
    function expression(stop) {
      const shells = [];
      while (i < stop) {
        if ((s[i] === "ω" || s[i] === "Ω") && s.startsWith("^{", i + 1) && closing[i + 2] === stop - 1) {
          shells.push({ base: s[i] === "ω" ? omega : Omega });
          i += 3;
        } else if (families.includes(s[i]) && s.startsWith("_{", i + 1) && closing[i + 2] === stop - 1) {
          shells.push({ level: families.indexOf(s[i]) + 1 });
          i += 3;
        } else if (s[i] === "ψ") {
          const open2 = s.startsWith("_{", i + 1) ? closing[i + 2] + 1 : i + 1;
          if (s[open2] !== "(" || closing[open2] !== stop - 1) break;
          i++;
          const sub2 = subscript();
          need("(");
          shells.push({ sub: sub2 });
        } else break;
        stop--;
      }
      let result2 = sum3();
      while (shells.length) {
        const { base: base2, sub: sub2, level } = shells.pop();
        need(sub2 ? ")" : "}");
        result2 = level ? point(level, result2) : base2 ? raise(base2, result2) : collapse3(sub2, result2);
      }
      return result2;
    }
    if (ready) {
      for (let start = s.length - 1; start >= 0; start--) {
        if (!closer[s[start]]) continue;
        i = start + 1;
        const value = sum3();
        if (i !== closing[start]) error("多出 " + s[i]);
        ready.set(start, value);
      }
      i = 0;
    }
    const result = ready ? sum3() : expression(s.length);
    if (i !== s.length) error("多出 " + s[i]);
    return result;
  }
  var D = point(1, successor(alpha));
  function projectionParts(s, arg) {
    return same(s, Omega) ? ["ψ(", arg, ")"] : ["ψ_{", s, "}(", arg, ")"];
  }
  function fixedPoint(index2) {
    let s = alpha, k = index2;
    if (compare(index2, alpha) >= 0) {
      let lead = index2;
      while (lead) {
        lead = unit(terms(lead)[0]);
        if (!lead || lead.kind === "point" && lead.level === 2) break;
        lead = lead.index ?? lead.exponent ?? lead.subscript;
      }
      if (lead && compare(index2, lead) > 0) {
        s = point(2, successor(lead.index));
        k = difference(lead, index2);
      } else s = point(2, add(index2, omega));
    }
    const out = ["ψ_{", s, "}(", boundary2(s, 1), "·", s];
    if (!isOne(k)) {
      if (k.kind === "sum") out.push("·(", k, ")");
      else out.push("·", k);
    }
    out.push(")");
    return out;
  }
  function parts(x, separate) {
    switch (x.kind) {
      case "number":
        return [String(x.value)];
      case "omegaLayer":
        return ["ω-P"];
      case "sum": {
        const out = [x.terms[0]];
        for (let i = 1; i < x.terms.length; i++) out.push("+", x.terms[i]);
        return out;
      }
      case "multiple":
        return [x.unit, "·", String(x.value)];
      case "projection":
        return projectionParts(x.subscript, x.argument);
      case "point": {
        if (x.level === 1 && same(x, D)) return ["D"];
        const name2 = levelName(x.level);
        return isOne(x.index) ? [name2] : [name2, "_{", x.index, "}"];
      }
      case "indexed": {
        if (x.spelling) return [x.spelling];
        const { name: name2 } = x;
        if (name2 === "OFP") return fixedPoint(x.index);
        if (name2 === "αfp") {
          const b = point(3, one), arg = times(times(boundary2(b, 2), b), x.index);
          if (isOne(x.index) || same(project(b, arg), x)) return projectionParts(b, arg);
        }
        if (isOne(x.index) && ["I", "M", "IFP", "MFP", "αfp"].includes(name2)) return [name2];
        return [name2, "_{", x.index, "}"];
      }
      case "power": {
        if (isOmega(x)) return ["ω"];
        const base2 = baseOf(x);
        if (isOmega(base2)) return ["ω^{", x.exponent, "}"];
        const { quotient, rest: rest2 } = divide(x.exponent, base2);
        if (base2.kind === "projection" && isOne(quotient) && compare(rest2, base2.subscript) < 0) {
          const factor2 = separate && (isSuccessor(rest2) || base2.subscript.level >= 2 && (same(base2.subscript, base2.argument) || principal(unit(rest2))));
          if (!factor2) return projectionParts(base2.subscript, add(base2.argument, rest2));
        }
        const out = isOne(quotient) ? [base2] : [base2, "^{", quotient, "}"];
        if (!isZero(rest2)) out.push("·", omegaPower(rest2));
        return out;
      }
    }
    throw new TypeError("无法显示的投影项 " + x.kind);
  }
  var rendered = /* @__PURE__ */ new WeakMap();
  function print(x) {
    if (!rendered.has(x)) rendered.set(x, render(x, false));
    return rendered.get(x);
  }
  var printFactors = (x) => render(x, true);
  function render(x, separate) {
    const buffer = [], stack = [x];
    while (stack.length) {
      const t = stack.pop();
      if (typeof t === "string") buffer.push(t);
      else {
        const list = parts(t, separate);
        for (let i = list.length - 1; i >= 0; i--) stack.push(list[i]);
      }
    }
    return buffer.join("");
  }

  // ../src/Literal.mjs
  function enter2(parent, point3, args) {
    let scope2 = parent;
    while (scope2 && comparePoints(scope2.point, point3) >= 0) scope2 = scope2.scope;
    const expected = scope2 ? after(scope2.point, point3.level) : Omega;
    if (comparePoints(point3, expected)) return different();
    return { point: point3, scope: scope2, first: args.length && unit(args[0]) };
  }
  var second = after(alpha, 2);
  var secondBoundary2 = boundary2(second, 1);
  var opensSecond = (s, scope2) => scope2 && same(s, second) && same(scope2.point, alpha);
  function startsScale(parent, local, x) {
    return parent && (opensSecond(local.point, local.scope) || parent.first === x && local.scope === parent);
  }
  function leading2({ point: s, scope: scope2 }, args) {
    if (opensSecond(s, scope2)) return secondBoundary2;
    if (!scope2 || args.length && comparePoints(name(unit(args[0])), s) > 0) return zero;
    if (s.level < scope2.point.level) return s;
    if (s.level === 1) return zero;
    const limit = boundary2(s, s.level - 1);
    return s.level > scope2.point.level ? times(limit, omega) : limit;
  }
  function literal(term) {
    if (isTop(term)) return print(upper);
    const todo = [{ term }], out = [];
    while (todo.length) {
      const job = todo.pop();
      if (typeof job === "string") {
        out.push(job);
        continue;
      }
      const { term: x, parent } = job;
      if (x.kind === "number") out.push(String(x.value));
      else if (x.kind === "multiple") todo.push("·" + x.value, { term: x.unit, parent });
      else if (x.kind === "sum") {
        for (let i = x.terms.length - 1; i >= 0; i--) {
          todo.push({ term: x.terms[i], parent });
          if (i) todo.push("+");
        }
      } else {
        const s = name(x), a = body(x), args = terms(a), local = enter2(parent, s, args), head = leading2(local, args);
        out.push(atStart(s) ? "ψ(" : "ψ_{" + print(s) + "}(");
        todo.push(")");
        if (isZero(a)) out.push(print(head));
        else if ((head === s || head === secondBoundary2) && startsScale(parent, local, x)) {
          out.push(print(head), "·ω");
          if (!isOne(a) || head === secondBoundary2) {
            out.push("^{");
            todo.push("}", { term: a, parent: local });
          }
        } else {
          if (!isZero(head)) out.push(print(head), "+");
          todo.push({ term: a, parent: local });
        }
      }
    }
    return out.join("");
  }
  function regular(s) {
    while (s) {
      if (s.kind !== "point") return false;
      const a = terms(s.index);
      if (a.length === 1) return a[0].kind === "number";
      if (a.length !== 2 || a[1].kind !== "number" || !(a[0].level > s.level)) return false;
      s = a[0];
    }
    return false;
  }
  var closed = (x) => x.kind === "number" || unit(x).kind === "projected";
  function ordered(args) {
    for (let i = 1; i < args.length; i++)
      if (compare2(unit(args[i - 1]), unit(args[i])) < 0) return different();
    return sum(args);
  }
  var different = () => {
    throw new SyntaxError("需要按通常的投影算术读入");
  };
  function syntax(prefixes) {
    return {
      sum: (xs) => join(xs.filter((x) => !isZero(x))),
      times: (x, y) => {
        if (y.kind === "number" && closed(x))
          return multiple(unit(x), coefficient(x) * BigInt(y.value));
        if (x.kind === "point" && y.kind === "power") return { kind: "scale", base: x, exponent: y.exponent, explicit: y.explicit };
        return different();
      },
      power: (x, e) => isOmega(x) ? { kind: "power", exponent: e, explicit: true } : different(),
      project(s, t) {
        if (!regular(s)) return different();
        if (isOne(s.index) && t.kind === "point" && t.level === s.level && isOmega(t.index)) {
          const point3 = after(s, s.level + 1), end = apply(point3);
          prefixes.set(end, { head: leading2({ point: point3, scope: { point: s } }, []) });
          return apply(s, end);
        }
        let args = terms(t), head = zero;
        if (t.kind === "scale" && (same(t.base, s) || t.explicit && same(s, second) && same(t.base, secondBoundary2))) {
          head = t.base;
          args = terms(t.exponent);
        } else if (args.length && !closed(args[0])) {
          head = args[0];
          args = args.slice(1);
          if (head.kind === "scale") {
            if (!isOne(head.exponent)) return different();
            head = times(head.base, omega);
          }
        }
        if (!args.every(closed)) return different();
        const result = apply(s, ordered(args));
        if (isOne(result) && !isZero(head)) return different();
        if (!isZero(head) || args.length > 1)
          prefixes.set(result, { head, scaled: t.kind === "scale", args });
        return result;
      }
    };
  }
  function parseLiteral(text) {
    const prefixes = /* @__PURE__ */ new WeakMap(), t = parse(text, syntax(prefixes));
    if (isTop(t)) return t;
    const todo = [{ args: terms(t) }];
    while (todo.length) {
      const { args: siblings, parent } = todo.pop();
      for (const term of siblings) {
        if (!closed(term)) return different();
        const u = unit(term), written = prefixes.get(u), args = written?.args ?? terms(body(u));
        const local = enter2(parent, name(u), args), expected = leading2(local, args);
        if (!same(written?.head ?? zero, expected)) return different();
        if ((expected === local.point || expected === secondBoundary2) && args.length && written.scaled !== startsScale(parent, local, u))
          return different();
        if (args.length) todo.push({ args, parent: local });
      }
    }
    return ordered(terms(t));
  }

  // ../src/Alignment.mjs
  function foldBelow(x) {
    const open2 = [];
    function find(t) {
      for (let i = open2.length - 1; i >= 0; i--) if (same(open2[i].original, t)) return open2[i].point;
    }
    function selected(s) {
      if (atStart(s)) return Omega;
      const earlier2 = find(s);
      if (earlier2) return earlier2;
      if (s.kind !== "point" || !isSuccessor(s.index)) return;
      const parent = find(origin(s));
      if (parent) return after(parent, 1);
    }
    function atom(t, place) {
      if (isOne(t)) return one;
      let core = baseOf(t), exponent2 = difference(log(core), log(t));
      if (isOmega(core)) return apply(Omega, argument(log(t)));
      if (core.kind === "projection") {
        const target = selected(core.subscript);
        if (!target) throw new RangeError("藏层投影没有相同初值的开点");
        open2.push({ original: core.subscript, point: target });
        const a = argument(add(core.argument, exponent2));
        open2.pop();
        return apply(target, a);
      }
      if (core.kind !== "point") throw new RangeError("藏层式含未配对的点");
      let point3 = find(core);
      if (point3) return apply(after(point3, 1), argument(exponent2));
      if (!isSuccessor(core.index) || !place) throw new RangeError("点的后继不在当前投影层");
      point3 = find(origin(core));
      if (!point3 || !same(point3, place)) throw new RangeError("点的初值与当前作用域不合");
      const child2 = after(point3, 1);
      return apply(child2, apply(after(child2, 1), argument(exponent2)));
    }
    function argument(t) {
      return sum(terms(t).map((v) => multiple(atom(unit(v), open2.at(-1)?.point), coefficient(v))));
    }
    return argument(x);
  }
  function relativeLimit(x) {
    if (x.kind !== "projection" || !atStart(x.subscript)) return;
    const scopes = [];
    let t = x;
    while (t.kind === "projection" && t.subscript.kind === "point" && isOne(t.subscript.index) && t.subscript.level === scopes.length + 1) {
      scopes.push(t.subscript);
      t = t.argument;
    }
    const s = scopes.at(-1);
    if (scopes.length < 2 || t.kind !== "point" || t.level !== s.level - 1) return;
    const digits2 = terms(t.index);
    if (digits2.length !== 2 || !same(digits2[0], s)) return;
    const n = digits2[1];
    if (!isOmega(n) && !(n.kind === "number" && BigInt(n.value) > 1n)) return;
    const second4 = after(s, s.level);
    let a = isOmega(n) ? apply(second4, one) : multiple(apply(second4), BigInt(n.value) - 1n);
    while (scopes.length) a = apply(scopes.pop(), a);
    return a;
  }
  function align(x) {
    if (x.kind !== "projection" || x.subscript.kind !== "point" || !atStart(x.subscript)) return;
    const t = x.argument;
    if (t.kind !== "projection" || t.subscript.kind !== "point" || t.subscript.level !== 2 || !isOne(t.subscript.index)) return;
    const limit = relativeLimit(x);
    if (limit) return limit;
    const head = baseOf(unit(terms(t.argument)[0] ?? zero));
    if (head.kind !== "projection" || !same(origin(head.subscript), t.subscript)) return;
    return foldBelow(x);
  }

  // ../src/Lower.mjs
  var edge = boundary2(alpha, 1);
  var inaccessible = indexed("I");
  var square = times(inaccessible, inaccessible);
  var powerD = power(edge, edge);
  var critical = [
    { name: "MFP", place: powerD },
    { name: "IFP", place: edge }
  ];
  for (const rec of critical) {
    rec.gap = project(alpha, times(edge, times(rec.place, edge)));
    rec.increment = times(rec.place, rec.gap);
  }
  function at(v) {
    if (isZero(v)) return one;
    if (compare(v, inaccessible) < 0) return point(1, v);
    if (compare(v, square) < 0) return project(inaccessible, v);
    if (compare(v, alpha) < 0) return point(1, v);
    if (compare(v, edge) < 0) {
      const [high, low] = split(v, alpha);
      const start = project(alpha, times(edge, high));
      return isZero(low) ? start : point(1, add(start, low));
    }
    for (const rec of critical) {
      if (compare(v, rec.increment) < 0) continue;
      const { quotient, rest: rest2 } = divide(v, rec.increment);
      if (compare(quotient, rec.gap) < 0) {
        v = add(times(rec.place, indexed(rec.name, quotient)), rest2);
        break;
      }
    }
    return project(alpha, times(edge, v));
  }
  function bindIndex(x, v, opening) {
    const q = x.scope;
    x.base = opening ? v : q?.base;
    x.start = opening ? q?.bound ?? alpha : q?.start;
    x.bound = opening ? after(x.start, 2) : q?.bound;
    x.limit = opening ? boundary2(x.bound, 1) : q?.limit ?? edge;
  }
  function ownerOf(x, point3) {
    while (x.scope?.base && compare(point3, x.start) < 0) x = x.scope;
    return x;
  }
  function enumerationFactor(name2, bound, limit) {
    if (name2 === "OFP") return bound;
    if (name2 === "I") return limit;
    if (name2 === "M") return power(limit, limit);
  }
  function unfoldEnumeration(point3, factor2, scope2) {
    const idx = terms(point3.index), top = idx[0];
    if (top?.kind === "indexed" && same(indexed(point3.name, top), top)) {
      const prefix = scope2 ? foldedStep(scope2, top) : address(top);
      if (prefix) return add(prefix, times(factor2, join(idx.slice(1))));
    }
    return times(factor2, scope2 ? difference(scope2.start, point3.index) : point3.index);
  }
  function foldedStep(x, point3) {
    if (point3.kind === "projection" && same(point3.subscript, x.bound)) {
      const { quotient, rest: rest2 } = divide(point3.argument, x.limit);
      if (isZero(rest2) && compare(quotient, x.bound) >= 0) return quotient;
    }
    if (point3.kind !== "indexed" || compare(point3.index, x.start) <= 0 || compare(point3.index, x.bound) >= 0) return;
    const factor2 = enumerationFactor(point3.name, x.bound, x.limit);
    if (factor2) return unfoldEnumeration(point3, factor2, x);
  }
  function addressAt(x, v) {
    const h = unit(terms(v)[0]);
    let first4 = baseOf(h);
    for (; ; ) {
      if (first4.kind === "point" && first4.level === 1) first4 = baseOf(unit(terms(first4.index)[0]));
      else if (first4.kind === "projection" && first4.subscript.level === 1) first4 = first4.subscript;
      else break;
    }
    const step = foldedStep(x, first4);
    if (step) {
      return add(x.base, step, h === first4 ? difference(h, v) : v);
    }
    return add(x.base, difference(x.start, v));
  }
  function location(v, x) {
    if (x?.base) {
      const step = difference(x.base, v);
      const [high, low] = split(step, x.bound);
      if (isZero(high)) return add(x.start, low);
      const argument = times(x.limit, high);
      const point3 = project(x.bound, argument);
      const local = point3.kind === "indexed" ? { ...point3, spelling: { kind: "projection", subscript: x.bound, argument } } : point3;
      return add(local, low);
    }
    if (isZero(v)) return v;
    const p = at(v);
    return p.kind === "point" && p.level === 1 ? p.index : p;
  }
  function indexTail(v, index2, absolute) {
    if (compare(index2, alpha) >= 0) return;
    const start = location(v);
    if (compare(index2, start) <= 0) return;
    const tail2 = difference(start, index2);
    if (compare(absolute, v) < 0 || !same(tail2, index2)) return tail2;
  }
  function split(t, threshold) {
    const a = terms(t);
    let i = 0;
    while (i < a.length && compare(a[i], threshold) >= 0) i++;
    if (!i) return [zero, t];
    if (i === a.length) return [t, zero];
    return [join(a.slice(0, i)), join(a.slice(i))];
  }
  function structure(nodes) {
    const path = [];
    for (const x of nodes) {
      path[x.depth] = x;
      const next2 = nodes[x.i + 1];
      if (x.marker || !x.scope || !next2) continue;
      if (next2.scope === x.scope && next2.parent === x.scope && next2.marker) x.up = next2;
      else if (next2.depth > x.scope.depth + 1) {
        const y = path[x.scope.depth + 1];
        if (y.marker && y.scope === x.scope) {
          x.up = y;
          if (path[y.depth + 1].marker) x.chain = true;
        }
      }
      if (x.up && !x.chain) x.up.used = true;
    }
    for (const x of nodes) {
      let y = x.kids.at(-1), prev = nodes[x.i - 1];
      if (prev?.chain && prev.up === x.parent && !x.scope && !y) x.skip = true;
      if (x.used && (!y || y.marker || y.skip || !y.scope && !y.kids.length && nodes[y.i - 1].chain && nodes[y.i - 1].up === x)) x.skip = true;
    }
  }
  function lowForward(nodes) {
    structure(nodes);
    const repeat = (x, t, end) => !end || end.i >= x.end ? times(t, natural(x.copies)) : t;
    function marker(x, end) {
      const limit = x.scope?.limit ?? edge;
      if (!end && x.step) return x.step;
      if (end) {
        let y = end;
        for (let t = end; t && t !== x; t = t.parent) if (!t.marker) y = t;
        end = y;
        if (y.stop) return y.stop;
      }
      function decorate(y) {
        if (y === end) return limit;
        if (!y.marker) return repeat(y, value(y, end).x, end);
        const s2 = add(...y.kids.filter((k) => !end || k.i <= end.i).map(decorate));
        return repeat(y, omegaPower(add(limit, s2)), end);
      }
      let terms3 = [];
      for (const digit3 of x.kids) if (digit3.marker && (!end || digit3.i <= end.i)) {
        terms3.push(repeat(digit3, omegaPower(add(...digit3.kids.filter((j) => !end || j.i <= end.i).map(decorate))), end));
      }
      let s = add(...terms3);
      if (compare(s, limit) < 0) s = add(one, s);
      else if (!end) {
        let last2 = x.kids.findLast((t) => t.marker && t.kids.length);
        if (last2) {
          while (last2.marker && last2.kids.length) last2 = last2.kids.at(-1);
        }
        if ((!last2 || last2.marker) && compare(split(s, limit)[1], omega) < 0) s = successor(s);
      }
      const delta = omegaPower(s);
      if (!end) x.step = delta;
      else end.stop = delta;
      return delta;
    }
    function index2(x) {
      if (!x?.scope) return zero;
      if (x.v) return x.v;
      const v = index2(x.scope);
      const d = x.marker ? marker(x) : x.up ? marker(x.up, x.chain ? x : void 0) : one;
      return x.v = add(v, d);
    }
    function begin(x, end) {
      const v = index2(x);
      bindIndex(x, v, x.chain);
      const loc = location(v, x);
      const s = point(1, successor(loc));
      if (!end) for (let i = x.kids.length - 1; i > 0; i--) {
        const next2 = x.kids[i];
        if (nodes[next2.i - 1].up === next2) marker(next2);
      }
      return { node: x, v, loc, s, a: zero, next: 0 };
    }
    function include(parent, k, y, end) {
      const { node, loc, v, a } = parent;
      if (compare(y.x, node.base ? point(1, loc) : at(v)) > 0 && compare(y.a, a) > 0) {
        const [h, l] = split(y.a, y.s);
        parent.a = isZero(l) ? h : add(h, y.x);
        if (k.copies > 1n) parent.a = add(parent.a, times(y.x, natural(k.copies - 1n)));
      } else parent.a = add(a, repeat(k, y.x, end));
    }
    function value(x, end) {
      if (x.val && !end) return x.val;
      const stack = [begin(x, end)];
      for (; ; ) {
        const top = stack.at(-1), k = top.node.kids[top.next++];
        if (k && (!end || k.i <= end.i)) {
          if (k.skip || k.marker && top.node.marker) continue;
          if (k.val && !end) include(top, k, k.val, end);
          else stack.push(begin(k, end));
          continue;
        }
        const { node, a, s, v } = stack.pop();
        const r = { a, s, v, x: project(s, a) };
        if (!end) node.val = r;
        if (!stack.length) return r;
        include(stack.at(-1), node, r, end);
      }
    }
    return value(nodes[0]).x;
  }
  function removeFixed(v) {
    for (const record of critical) {
      const unit2 = indexed(record.name);
      const block = times(record.place, unit2);
      if (compare(v, block) < 0) continue;
      const split22 = divide(v, record.place);
      const h = terms(split22.quotient);
      const f = h[0];
      if (f?.name === record.name) return add(times(record.increment, f.index), times(record.place, join(h.slice(1))), split22.rest);
    }
    return v;
  }
  function address(index2, scope2) {
    if (compare(index2, indexed("OFP")) < 0) return index2;
    const items = terms(index2);
    if (!items.length) return index2;
    const h = unit(items[0]);
    function suffix() {
      if (coefficient(items[0]) > 0xffffffffn)
        throw new RangeError("还原 Ω 下标所需的作用域数超过 JS 数组长度");
      return difference(h, index2);
    }
    if (h.kind === "indexed") {
      if (scope2?.base && foldedStep(ownerOf(scope2, h), h)) return index2;
      const fac = critical.find((r) => r.name === h.name)?.increment ?? enumerationFactor(h.name, alpha, edge);
      if (fac) return add(unfoldEnumeration(h, fac), suffix());
    }
    if (h.kind === "projection" && same(h.subscript, alpha) && compare(h.argument, edge) >= 0) {
      const { quotient, rest: rest2 } = divide(h.argument, edge);
      if (isZero(rest2)) return add(removeFixed(quotient), suffix());
      if (same(rest2, alpha) && !isZero(quotient)) return add(quotient, one, suffix());
    }
    return index2;
  }
  function understand(x, scope2) {
    const k = baseOf(x);
    if (isOmega(k)) return { v: zero, body: log(x) };
    if (k.kind === "point" && k.level === 2) return { v: k, body: difference(k, log(x)) };
    let v, body2 = difference(k, log(x));
    if (scope2?.base && compare(k, alpha) >= 0 && foldedStep(ownerOf(scope2, k), k)) return { v: k, body: body2 };
    if (k.kind === "projection" && k.subscript.kind === "point" && k.subscript.level === 1) {
      v = address(predecessor(k.subscript.index), scope2);
      body2 = add(k.argument, body2);
    } else if (k.kind === "point" && k.level === 1) v = address(k.index, scope2);
    else {
      v = address(k);
      if (same(k, v)) throw new RangeError("未能还原投影点 " + print(k) + " 的下标");
    }
    return { v, body: body2 };
  }
  function expandIndices(value) {
    const result = [], pending = [];
    const heads = /* @__PURE__ */ new Map();
    function indexHead(t) {
      if (t.kind !== "point" || t.level !== 1) return;
      if (heads.has(t)) return heads.get(t);
      const path = [];
      while (t.kind === "point" && t.level === 1 && !heads.has(t)) {
        path.push(t);
        if (t.index.kind === "sum" || t.index.kind === "multiple") {
          heads.set(t, unit(terms(t.index)[0]));
          break;
        }
        t = t.index;
      }
      const head = heads.get(t);
      for (const u of path) heads.set(u, head);
      return head;
    }
    function emit(p, q, z, v, step, copies = 1n) {
      const point3 = q ? after(q.point, z ? 2 : 1) : Omega;
      const o = { parent: p, scope: q, point: point3, copies, marker: z, v, step, depth: p ? p.depth + 1 : 0 };
      if (!z && q && p !== q) q.lastReturn = Math.max(q.lastReturn ?? -1, result.length);
      result.push(o);
      return o;
    }
    function lower2(a, x, cut2, block) {
      if (isZero(x)) return;
      const limit = block.scope?.limit ?? edge;
      const xs = terms(x);
      let carried = zero;
      for (let i = 0; i < xs.length; i++) {
        let k = xs[i], n = coefficient(k), t = unit(k);
        if (compare(t, limit) >= 0) {
          lower2(
            emit(a, a.scope, 1, a.v, a.step, n),
            removeEdge(t, limit),
            (y) => cut2(add(carried, omegaPower(add(limit, y)))),
            block
          );
        } else {
          const q = a.scope, top = baseOf(t);
          const { v, body: body2 } = understand(t, q), d = cut2(add(carried, limit));
          if (v.kind === "point" && v.level === 2 && compare(top, v) >= 0) {
            let root2 = a;
            while (root2.marker) root2 = root2.scope;
            if (root2.bound && compare(v, root2.bound) < 0) {
              root2 = ownerOf(root2, v);
              writeDigit(a, root2.base, body2, root2.cut, n, true);
            } else writeDigit(a, add(root2.v, d), body2, d, n, true);
          } else {
            let local = v;
            if (q?.base && compare(top, alpha) >= 0) {
              const owner = ownerOf(q, top);
              local = addressAt(owner, v);
            }
            if (indexHead(top)?.name === "OFP") {
              for (let scope2 = q; scope2 && !scope2.base && compare(scope2.v, inaccessible) >= 0; scope2 = scope2.scope) {
                const tail2 = indexTail(scope2.v, top.index, v);
                if (!tail2) continue;
                local = add(scope2.v, tail2);
                break;
              }
            }
            const leaf = writeDigit(a, local, body2, d, n);
            if (leaf.relay) {
              if (leaf.scope === q) block.deferred = true;
              const closed2 = cut2(add(carried, at(d)));
              leaf.across = compare(leaf.step, closed2) >= 0;
            }
          }
        }
        carried = add(carried, k);
      }
    }
    function removeEdge(t, limit) {
      const e = difference(limit, log(t));
      if (compare(e, t) >= 0) throw new RangeError("不能在当前作用域内消去 " + print(limit) + "，指数仍是 " + print(e));
      return e;
    }
    function digits2(a) {
      const limit = a.scope?.limit ?? edge;
      let e = log(a.step);
      const [high, rest2] = split(e, limit);
      if (!isZero(high) && !isZero(rest2) && compare(rest2, omega) < 0) {
        let tail2 = log(unit(terms(high).at(-1)));
        while (!isZero(tail2) && compare(unit(terms(tail2).at(-1)), limit) >= 0) {
          tail2 = removeEdge(unit(terms(tail2).at(-1)), limit);
        }
        if (isZero(tail2)) e = predecessor(e);
      } else e = difference(one, e);
      let prefix = zero;
      for (let term of terms(e)) {
        const x = unit(term), n = coefficient(term);
        lower2(emit(a, a.scope, 1, a.v, a.step, n), log(x), (y) => omegaPower(add(prefix, omegaPower(y))), a);
        prefix = add(prefix, term);
      }
    }
    function pick(p, v, decorated = false) {
      if (isZero(v)) return { scope: void 0, v, step: zero, marker: false };
      if (!p) throw new RangeError("外层仍含未投影的下标 " + print(v));
      let q = p;
      if (decorated) {
        while (q && q.marker) q = q.scope;
      } else if (p.marker) q = p.scope;
      q = scopeBelow(q, v, compare, "v");
      if (!q) throw new RangeError("下标 " + print(v) + " 没有可引用的投影点");
      const delta = difference(q.v, v);
      let step = unit(terms(delta)[0]);
      if (!decorated && p.marker && compare(v, p.v) >= 0) {
        step = p.step;
        q = p.scope;
      }
      return { scope: q, step, v: add(q.v, step), marker: !isOne(step) && p === q };
    }
    function open2(p, v, body2, decorated = false, cut2, copies = 1n, self2 = false) {
      const a = pick(p, v, decorated);
      const returns = decorated && !self2 && a.scope === p.scope && !p.scope?.base && !isZero(v) && !isOne(a.step) && !isZero(body2);
      const relay = returns || !same(a.v, v);
      if (relay && !decorated) throw new RangeError("当前层只能还原到 " + print(a.v) + "，无法继续到 " + print(v));
      if (relay) {
        v = a.v;
        body2 = zero;
      }
      const o = emit(p, a.scope, a.marker, v, a.step, copies);
      bindIndex(o, v, self2);
      o.cut = cut2;
      o.relay = relay;
      if (o.marker) {
        digits2(o);
        o.hasBody = !isZero(body2);
      } else if (!isZero(v) && !isOne(a.step)) pending.push([o, result.length]);
      return o;
    }
    function writeDigit(p, v, body2, cut2, copies, self2) {
      const o = open2(p, v, body2, true, cut2, copies, self2);
      if (!o.deferred && !o.relay && !isZero(body2)) list(o, body2);
      return o;
    }
    function visibleBound({ v, scope: scope2 }) {
      return point(1, successor(location(v, scope2)));
    }
    function completeIndex(x) {
      const m = emit(x.scope, x.scope, 1, x.v, x.step);
      digits2(m);
    }
    function finishIndex(parent, next2) {
      let first4, last2, following;
      while (pending.length) {
        const [x, k] = pending.at(-1);
        if (k !== result.length || x.scope !== parent || !x.cut || x.relay || same(x.step, x.cut)) break;
        if (next2) {
          following ??= understand(unit(next2), parent);
          if (!isZero(following.body) && same(following.v, x.v)) break;
        }
        pending.pop();
        completeIndex(x);
        first4 ??= x;
        last2 = x;
      }
      if (!last2 || !next2) return;
      const leaf = result.at(-1);
      if (!leaf.marker && leaf.scope === parent) last2 = leaf;
      if (compare(next2, visibleBound(last2)) >= 0) {
        for (let x = first4; x !== parent; x = x.parent) x.copies = 1n;
        last2.relay = true;
      }
    }
    function list(parent, body2) {
      const stack = [entries(parent, body2)];
      while (stack.length) {
        const { done, value: value2 } = stack.at(-1).next();
        if (done) stack.pop();
        else if (value2) stack.push(value2);
      }
    }
    function child2(p, v, body2, copies = 1n, owner) {
      const o = open2(p, v, body2, false, owner?.cut, copies, !!owner);
      if (!o.deferred && !isZero(body2)) return entries(o, body2);
    }
    function* entries(parent, body2, from = 0) {
      const base2 = result.length;
      const xs = terms(body2);
      let nested2 = false, restored;
      for (let i = from; i < xs.length; i++) {
        const t = unit(xs[i]), n = coefficient(xs[i]);
        const top = baseOf(t);
        let { v, body: inner } = understand(t, parent);
        if (parent?.base && compare(top, alpha) >= 0) {
          let owner = ownerOf(parent, top);
          if (same(v, owner.start)) {
            while (owner.scope?.base && same(owner.base, owner.scope.base)) owner = owner.scope;
            yield child2(parent, owner.base, inner, n, owner);
            continue;
          }
          v = addressAt(owner, v);
        } else if (parent && compare(parent.v, inaccessible) >= 0 && compare(top, at(parent.v)) > 0) {
          const isI = top.kind === "indexed" && top.name === "I";
          if (top.level === 1 || isI) {
            const tail3 = indexTail(parent.v, top.index, v);
            if (tail3) v = add(parent.v, isI ? times(edge, tail3) : tail3);
          }
          if (isI && same(v, add(parent.v, edge))) v = add(parent.v, top);
        }
        if (parent && !parent.base) {
          if (compare(parent.v, alpha) >= 0 && compare(v, parent.v) < 0) {
            const order = compare(at(v), at(parent.v));
            if (!order) v = parent.v;
            else if (order > 0 && compare(parent.v, edge) >= 0) v = add(parent.v, v);
          }
          const head = indexHead(top);
          if (head) nested2 = true;
          if (head?.name === "OFP") {
            const start = address(head);
            if (compare(parent.v, start) < 0 && compare(v, start) < 0) v = add(start, v);
          }
        }
        const a = pick(parent, v);
        if (compare(a.v, v) < 0) {
          const [h, rest2] = split(body2, visibleBound(a)), first4 = terms(rest2)[0];
          if (isZero(h)) throw new RangeError("无法提取 " + print(t) + " 在当前投影层的高项");
          if (!first4 || compare(unit(first4), project(visibleBound(a), h)) <= 0) {
            const start = result.length;
            yield child2(parent, a.v, h);
            if (h === body2) restored = { start, end: result.length, v: a.v };
          }
          const next2 = xs.length - terms(rest2).length;
          if (next2 <= i) throw new RangeError("高项未包含当前项 " + print(t));
          i = next2 - 1;
        } else yield child2(parent, v, inner, n);
        if (parent && !parent.marker) finishIndex(parent, n > 1n ? t : xs[i + 1]);
      }
      if (!parent || parent.marker) return;
      let tail2;
      for (let i = base2; i < result.length && i <= (parent.lastReturn ?? -1); i++) {
        const col = result[i];
        if (col.marker || col.scope !== parent || col.parent === parent) continue;
        const inner = !col.relay && !isOne(col.step);
        if (inner && (!nested2 || !col.cut || !col.parent.marker || col.parent.scope !== parent || compare(col.step, at(col.cut)) >= 0)) continue;
        let root2 = col, y = result[i + 1];
        for (; ; ) {
          if (root2.copies > 1n && (!y || y.depth <= root2.depth)) y = root2;
          if (root2.parent === parent) break;
          root2 = root2.parent;
        }
        if (inner) {
          const head = indexHead(col.step);
          if ((!head || compare(address(head), parent.v) <= 0) && !(y?.depth > root2.depth)) continue;
          if (compare(col.step, root2.step) >= 0) continue;
        } else if (!col.relay && !(y?.marker && y.parent === parent) && !(root2.marker && y?.depth > root2.depth)) continue;
        const [h, rest2] = split(body2, visibleBound(col));
        if (isZero(h)) throw new RangeError("无法在 " + print(body2) + " 中恢复换层所需的高项");
        const across = col.across && (col.parent.scope === parent || compare(col.step, root2.step) >= 0);
        if (!across) for (let x = col; x !== parent; x = x.parent) x.copies = 1n;
        const reuse = !across && tail2 === void 0 && h === body2 && restored?.start === i + 1 && restored.end === result.length && same(restored.v, col.v);
        if (!reuse) {
          result.length = across ? result.indexOf(root2) : i + 1;
          while (pending.length && pending.at(-1)[1] > result.length) pending.pop();
          const first4 = terms(rest2)[0];
          if (!first4 || compare(unit(first4), project(visibleBound(col), h)) <= 0) yield child2(parent, col.v, h);
        }
        tail2 = xs.length - terms(rest2).length;
        if (!nested2 || across || !result[i + 1]?.marker || result[i + 1].parent !== parent || compare(col.step, root2.step) >= 0) break;
      }
      if (tail2 !== void 0 && tail2 < xs.length) yield entries(parent, body2, tail2);
    }
    list(void 0, value);
    while (pending.length) {
      const [x, k] = pending.pop();
      const y = result[k];
      if (y && y.depth > x.scope.depth + 2) continue;
      let root2 = x, branch, slot = x;
      while (root2.parent !== x.scope) {
        branch = root2;
        if (!root2.marker) slot = root2;
        root2 = root2.parent;
      }
      if (branch?.marker && slot.cut && same(x.step, slot.cut)) {
        const d = x.scope.depth + 2;
        if (!y || y.depth < d || y.depth === d && !y.scope && (!result[k + 1] || result[k + 1].depth <= d)) result.splice(k, 0, { point: Omega, depth: d });
        continue;
      }
      if (y && (y.depth > x.scope.depth + 1 || y.marker && y.depth === x.scope.depth + 1 && y.hasBody && same(x.step, y.step))) continue;
      const tail2 = result.splice(k);
      completeIndex(x);
      for (const item of tail2) result.push(item);
    }
    return result;
  }
  function lowInverse(value) {
    return reassemble(expandIndices(value));
  }

  // ../src/Higher.mjs
  function pointAfter(owner, level) {
    let h = owner;
    while (h) {
      if (h.source && !h.relative && level > 1) h = h.source.relative ? h.source.source : h.source;
      if (h.point.level >= level) break;
      h = h.owner;
    }
    if (!h) return first(level);
    const a = h.point;
    if (a.level === level) return point(level, successor(a.index));
    if (a.level === level + 1) return point(level, add(a, natural(2)));
    return boundary2(boundary2(a, a.level - 1), level);
  }
  function initial(owner, point3) {
    if (!owner) return zero;
    const level = point3.level, before = owner.point.level;
    if (before > level && owner.series && level === 2) return times(boundary2(point3, 1), omega);
    if (before > level) return point3;
    if (level === 1) return zero;
    const edge3 = boundary2(point3, level - 1);
    return before === level ? owner.owner?.point.level < level && !isOne(owner.point.index) ? successor(edge3) : edge3 : times(edge3, omega);
  }
  function make(owner, level) {
    if (owner?.relative) return { ...make(owner.source, level), owner };
    if (level === 2 && owner?.series && owner.point.level > level) {
      const point22 = pointAfter(owner, level), low2 = child(child(owner, 1), 2).sub;
      return { point: point22, owner, low: low2, sub: point(1, successor(low2.index)), start: zero };
    }
    if (level === 1 && owner?.series) {
      const sub2 = point(1, successor(owner.sub.index));
      return { point: sub2, owner, sub: sub2, low: owner.sub, start: zero };
    }
    const point3 = pointAfter(owner, level), start = initial(owner, point3);
    if (level >= 2 && level === owner?.point.level && !owner.closed && (isOne(owner.point.index) || owner.series)) {
      const sub2 = pointAfter({ point: point3, owner }, 1);
      return { series: true, point: point3, owner, sub: sub2, low: origin(sub2), start: zero };
    }
    if (owner?.point?.level === level && owner.sub !== owner.point && !owner.series && level === 2) {
      const sub2 = child(child(owner, 1), 2).sub;
      return { point: point3, owner, low: sub2, sub: point(1, successor(sub2.index)), start: zero };
    }
    const low = project(point3, start);
    const viewed = owner && owner.point.level < level && !isOne(point3.index);
    const sub = viewed ? point(1, successor(low.level === 1 ? low.index : low)) : point3;
    return { owner, point: point3, start: viewed ? zero : start, low, sub };
  }
  function child(owner, level) {
    if (owner.relative && level === 1) return secondLower(owner);
    const children2 = owner.children ??= /* @__PURE__ */ new Map();
    let descriptor = children2.get(level);
    if (!descriptor) children2.set(level, descriptor = make(owner, level));
    return descriptor;
  }
  function split2(t, threshold) {
    const a = terms(t);
    let i = 0;
    while (i < a.length && compare(a[i], threshold) >= 0) i++;
    if (!i) return [zero, t];
    if (i === a.length) return [t, zero];
    return [join(a.slice(0, i)), join(a.slice(i))];
  }
  function relative(label, t, back = false) {
    if (!label.series || label.point.level !== 2) return t;
    const high = child(label, 2).low;
    const limit = child(child(label, 1), 2).sub;
    if (compare(t, back ? limit : high) < 0 || back && compare(t, high) >= 0) return t;
    const { quotient, rest: rest2 } = divide(t, back ? limit : high);
    const bound = label.point.level === 2 ? child(label, 2).point : high;
    if (compare(rest2, limit) >= 0 || compare(quotient, bound) >= 0) return t;
    return add(times(back ? high : limit, quotient), rest2);
  }
  function boundValue(label, t) {
    return project(label.sub, relative(label, t));
  }
  function lift(parent, current, t, seriesHead2) {
    if (current.series && parent === current.owner && seriesHead2 && compare(t, current.sub) >= 0) {
      const [high, low] = split2(t, child(current, 2).low);
      return isZero(low) ? high : add(high, boundValue(current, t));
    }
    if (parent && current.owner === parent && current.point.level === 1 && parent.sub.level === 1 && (parent.series || parent.point.level === 1)) {
      const [high, low] = split2(t, current.point);
      if (!isZero(high)) return isZero(low) ? high : add(high, boundValue(current, t));
    }
    if (current.sub !== current.point && !current.series && current.owner === parent) return viewValue(current, t);
    return boundValue(current, t);
  }
  function collect(start, reverse) {
    const a = terms(start).slice();
    for (let i = reverse.length - 1; i >= 0; i--) for (const t of terms(reverse[i])) {
      const top = unit(t);
      while (a.length && compare(unit(a.at(-1)), top) < 0) a.pop();
      if (a.length && same(unit(a.at(-1)), top)) {
        a.push(multiple(top, coefficient(a.pop()) + coefficient(t)));
      } else a.push(t);
    }
    return join(a);
  }
  function scaled(label) {
    return label.point.level > 1 && isOne(label.point.index);
  }
  var alphaBoundary = boundary2(alpha, 1);
  function multiplies(label, role) {
    return label.series || role === 1 && label.point.level > 2;
  }
  function withHead(label, e) {
    const edge3 = boundary2(label.point, label.point.level - 1);
    return omegaPower(add(edge3, e));
  }
  function activeArgument(label, arg) {
    const self2 = label.low;
    const [top, rest2] = split2(arg, self2);
    if (isZero(top)) return add(label.start, arg);
    const edge3 = boundary2(label.point, label.point.level - 1);
    const middle = divide(top, self2).quotient;
    let q = add(one, middle);
    if (compare(q, edge3) >= 0) q = successor(q);
    return add(times(edge3, omegaPower(q)), rest2);
  }
  function virtual(owner) {
    if (owner.virtual) return owner.virtual;
    const p = child(owner.relative ? owner.source : owner, 1).point;
    return owner.virtual = { source: owner, owner: owner.owner, point: p, sub: p, start: zero, low: origin(p) };
  }
  function isRise(label) {
    return label.sub !== label.point && !label.series && !label.owner.owner?.series && label.owner.point.level < label.point.level;
  }
  function viewValue(label, t, first4 = true) {
    const x = project(label.sub, t);
    if (first4 && isRise(label) && compare(t, label.sub) >= 0) {
      const [high, low] = split2(t, label.sub);
      return isZero(low) ? high : add(high, x);
    }
    return x;
  }
  var secondAlpha = after(alpha, 2);
  var secondBoundary3 = boundary2(secondAlpha, 1);
  function nextAlpha(label) {
    return label.relativePoint ??= {
      relative: true,
      source: label,
      owner: label.owner,
      point: secondAlpha,
      sub: secondAlpha,
      start: zero,
      low: alphaBoundary
    };
  }
  function secondLower(label) {
    return label.lower ??= {
      owner: label,
      point: secondBoundary3,
      sub: secondBoundary3,
      start: secondBoundary3,
      low: project(secondBoundary3, secondBoundary3)
    };
  }
  function secondSuccessor(t) {
    const { quotient, rest: rest2 } = divide(t, secondBoundary3);
    return compare(quotient, alphaBoundary) >= 0 || compare(rest2, alphaBoundary) >= 0;
  }
  var secondUnits = {
    OFP: times(secondBoundary3, secondAlpha),
    I: power(secondBoundary3, natural(2)),
    M: power(secondBoundary3, secondBoundary3)
  };
  function secondArgument(value) {
    const base2 = baseOf(value), tail2 = difference(base2, log(value));
    if (same(base2, alphaBoundary)) return tail2;
    if (base2.kind === "projection" && same(base2.subscript, secondAlpha))
      return add(base2.argument, tail2);
    const ordinary2 = base2.kind === "point" && base2.level === 1;
    const step = ordinary2 ? secondBoundary3 : base2.kind === "indexed" && secondUnits[base2.name];
    if (!step || compare(base2, alphaBoundary) <= 0) return;
    let start = ordinary2 ? alphaBoundary.index : alpha, prefix = zero;
    const first4 = baseOf(unit(terms(base2.index)[0]));
    if (!same(base2.index, first4) && first4.kind === "indexed" && (ordinary2 || base2.name === "OFP" && (first4.name === "I" || first4.name === "M") || base2.name === "I" && first4.name === "M")) {
      const before = secondArgument(first4);
      if (before) {
        start = first4;
        prefix = before;
      }
    }
    if (compare(base2.index, start) <= 0) return;
    const offset2 = difference(start, base2.index);
    return add(prefix, times(step, offset2), tail2);
  }
  function relativeBody(value, minimum) {
    if (value.kind !== "projection" || !same(value.subscript, alpha)) return;
    const arg = value.argument;
    if (arg.kind !== "power" || !isSuccessor(arg.exponent)) return;
    const t = secondArgument(omegaPower(predecessor(arg.exponent)));
    if (t && compare(t, minimum) >= 0) return t;
  }
  function secondScope(x) {
    const base2 = baseOf(x);
    if (base2.kind !== "projection" || !same(base2.subscript, alpha)) return;
    const parts2 = terms(base2.argument);
    if (!parts2.length || coefficient(parts2[0]) !== 1n) return;
    let body2 = secondArgument(parts2[0]);
    if (!body2 || compare(body2, secondBoundary3) < 0) return;
    if (secondSuccessor(body2)) {
      if (!isSuccessor(body2)) return;
      body2 = predecessor(body2);
    }
    const outer = add(join(parts2.slice(1)), difference(base2, log(x)));
    if (compare(outer, alpha) >= 0) return;
    const head = unit(terms(body2)[0]);
    if (head.kind === "point" && head.level === secondAlpha.level && same(head.index, successor(secondAlpha.index))) {
      const first4 = terms(body2)[0];
      body2 = join([multiple(unpoint(head, secondAlpha), coefficient(first4)), ...terms(body2).slice(1)]);
    } else body2 = unpoint(body2, secondAlpha);
    return { body: body2, outer, relative: true };
  }
  function endsAtBoundary(t) {
    let terms3 = terms(t), last2 = terms3.at(-1);
    if (last2?.kind === "number") last2 = terms3.at(-2);
    while (last2) {
      const u = unit(last2);
      if (u.kind !== "power" && u.kind !== "projection") return same(u, alphaBoundary);
      last2 = terms(u.kind === "power" ? u.exponent : u.argument).at(-1);
    }
    return false;
  }
  function moveSelf(t, point3, back = false) {
    const from = back ? secondAlpha : point3, to = back ? point3 : secondAlpha;
    function move(u) {
      if (same(u, from)) return to;
      if (u.kind === "projection" && compare(u.subscript, from) > 0) {
        const sub = move(u.subscript);
        if (sub !== u.subscript) return project(sub, mapArithmetic(u.argument, move));
      }
      if (u.kind !== "point" || u.level !== 1 || compare(u, from) <= 0) return u;
      const [anchor3] = terms(u.index);
      if (anchor3?.kind !== "point" || anchor3.level !== 2 || anchor3.index.kind !== "number") return u;
      if (compare(anchor3, back ? secondAlpha : alpha) > 0) {
        const index2 = back ? predecessor(anchor3.index) : successor(anchor3.index);
        return point(1, add(point(2, index2), difference(anchor3, u.index)));
      }
      if (!same(anchor3, back ? secondAlpha : alpha)) return u;
      const oldStart = back ? secondBoundary3.index : point3.index;
      const newStart = back ? point3.index : secondBoundary3.index;
      if (compare(u.index, oldStart) <= 0) return u;
      return point(1, add(newStart, difference(oldStart, u.index)));
    }
    return mapArithmetic(t, move);
  }
  function reopen(t, point3, inside = false) {
    const [high, low] = split2(t, point3);
    const initial3 = !inside && same(high, point3);
    const head = initial3 ? secondAlpha : project(secondAlpha, moveSelf(high, point3));
    const tail2 = mapArithmetic(low, (u) => u.kind === "projection" && same(u.subscript, point3) ? reopen(u.argument, point3, !initial3) : u);
    return times(head, omegaPower(tail2));
  }
  function closeAgain(x, point3) {
    const base2 = baseOf(x);
    let high;
    if (same(base2, secondAlpha)) high = point3;
    else if (base2.kind === "projection" && same(base2.subscript, secondAlpha)) {
      let body2 = base2.argument;
      if (body2.kind === "point" && body2.level === 2 && body2.index.kind === "number" && compare(body2, secondAlpha) > 0) body2 = unpoint(body2, alpha);
      high = moveSelf(body2, point3, true);
    } else return;
    const tail2 = mapArithmetic(difference(base2, log(x)), (u) => {
      const nested2 = closeAgain(u, point3);
      return nested2 ? project(point3, nested2) : u;
    });
    return add(high, tail2);
  }
  function withScope(label, args, tail2, first4, expose, returning) {
    const e = virtual(label), t = collect(zero, args), x = project(e.point, t);
    if (returning && !tail2.length) {
      const high = compare(t, child(e, 1).point) >= 0;
      if (high || endsAtBoundary(t)) {
        returning.changed = true;
        return times(high ? x : reopen(t, e.point, true), omega);
      }
    }
    if (expose && !tail2.length && same(label.point, alpha) && compare(t, e.point) >= 0) {
      const value = reopen(t, e.point);
      return viewValue(label, endsAtBoundary(t) ? times(value, omega) : value, first4);
    }
    if (label.sub !== label.point && compare(t, child(e, 1).point) >= 0 && compare(t, child(label, 2).low) < 0) {
      const [h, l] = split2(t, e.point);
      if (!isZero(h)) return viewValue(label, add(h, isZero(l) ? zero : x, collect(zero, tail2)), first4);
    }
    return viewValue(label, add(x, collect(zero, tail2)), first4);
  }
  function effective(x) {
    let previous = x.parent;
    while (previous.scope !== x.scope) previous = previous.scope;
    const bound = previous.context;
    if (bound.source?.point.level === x.point.level) return bound;
    return child(bound.owner, x.point.level);
  }
  var beta = first(3);
  var betaBase = boundary2(beta, 2);
  var betaEdge = boundary2(beta, 1);
  var firstSelf = after(alpha, 1);
  var selfValue = project(firstSelf, firstSelf);
  function inBeta(t, back = false) {
    return mapArithmetic(t, (u) => {
      if (back) {
        if (u.kind !== "projection" || !same(u.subscript, beta) || compare(u.argument, betaBase) < 0) return u;
        const { quotient, rest: rest2 } = divide(u.argument, betaBase);
        if (!isZero(rest2)) return u;
        const index3 = mapArithmetic(quotient, (v) => same(v, betaEdge) ? firstSelf : v);
        return index3 === quotient ? u : point(2, index3);
      }
      if (u.kind !== "point" || u.level !== 2) return u;
      const index2 = mapArithmetic(u.index, (v) => same(v, firstSelf) ? betaEdge : v);
      return index2 === u.index ? u : project(beta, times(betaBase, index2));
    });
  }
  function rightEnd(x) {
    while (!isZero(x)) {
      const last2 = unit(terms(x).at(-1));
      if (last2.kind === "power") {
        if (isSuccessor(last2.exponent)) return last2;
        const base2 = baseOf(last2);
        if (base2.kind === "projection" && same(base2.subscript, alpha)) return base2;
        x = last2.exponent;
      } else if (last2.kind === "projection" && !same(last2.subscript, alpha)) x = last2.argument;
      else return last2;
    }
    return zero;
  }
  function omegaEnd(x) {
    const last2 = rightEnd(x);
    if (last2.kind === "power") return true;
    if (last2.kind !== "indexed" && last2.kind !== "point") return false;
    const end = terms(last2.index).at(-1);
    return end && unit(end).kind === "power" && isSuccessor(log(end));
  }
  function repeatedSelf(t, point3) {
    const { quotient, rest: rest2 } = divide(t, point3);
    const base2 = baseOf(rest2);
    if (compare(quotient, one) > 0 && base2.kind === "projection" && same(base2.subscript, alpha)) return { quotient, rest: rest2 };
  }
  function asSecond(arg, context) {
    if (compare(arg, secondAlpha) < 0 || omegaEnd(arg)) return;
    const parts2 = terms(arg), last2 = unit(parts2.at(-1));
    const copies = parts2.length > 1 && same(baseOf(last2), selfValue) && repeatedSelf(log(last2), selfValue);
    if (copies) {
      const body2 = add(times(secondAlpha, copies.quotient), copies.rest);
      const value = times(project(secondAlpha, body2), omega);
      context.changed = true;
      return project(alpha, add(join(parts2.slice(0, -1)), multiple(value, coefficient(parts2.at(-1)))));
    }
    if (last2.kind === "projection" && same(last2.subscript, alpha) && omegaEnd(last2.argument) && same(last2, project(alpha, join(parts2.slice(0, -1))))) return;
    context.changed = true;
    return project(alpha, times(project(secondAlpha, inBeta(arg)), omega));
  }
  function argumentOf(x, first4, raising) {
    const { label, context, role, parent, args } = x;
    if (context.relative && context !== label) {
      const body2 = collect(zero, args);
      const whole = project(context.point, secondSuccessor(body2) ? successor(body2) : body2);
      return viewValue(label, add(whole, collect(zero, x.outer ?? [])), first4);
    }
    if (context !== label) return withScope(label, args, x.outer ?? [], first4, x.exposed, x.returning);
    const z = collect(zero, args);
    if (parent?.context === label && label.source && parent.label !== label && compare(z, label.point) < 0)
      return omegaPower(z);
    if (role === 1) {
      const argument2 = activeArgument(label, z);
      if (x.exposed && x.end === parent.end && x.copies === 1n && same(x.point, alpha) && parent.parent && same(parent.parent.point, alpha) && isSuccessor(log(argument2)))
        return successor(omegaPower(predecessor(log(argument2))));
      return x.exposed ? argument2 : project(label.point, argument2);
    }
    if (role === 2) return times(label.low, omegaPower(z));
    if (role === 3) return withHead(label, z);
    const argument = collect(label.start, args);
    if (raising) {
      const value = asSecond(argument, raising);
      if (value) return value;
    }
    return first4 ? lift(parent?.context, label, argument, x.kids[0]?.marker) : boundValue(label, argument);
  }
  function scope(context) {
    return context.root ??= make(void 0, 1);
  }
  function close(label) {
    return label.nested ??= { ...label, closed: true, children: void 0, virtual: void 0 };
  }
  function forward(nodes, context = {}) {
    const root2 = scope(context);
    for (const x of nodes) {
      const { parent, scope: scope2, point: point3 } = x, first4 = x.kids[0];
      const opens = first4?.scope === x;
      let label = !scope2 ? root2 : parent === scope2 ? child(parent.context, point3.level) : effective(x);
      if (context.raised && !first4 && x.end === nodes.length && same(point3, alpha) && label.source && same(label.source.point, alpha)) {
        let a = parent;
        while (a && !same(a.label.point, alpha)) a = a.parent;
        if (a?.parent?.point.level === 1) {
          label = label.source;
          context.changed = true;
        }
      }
      if (label.point.level > 1 && opens && first4.point.level > point3.level)
        label = close(label);
      const change = !label.series && label.point.level > 1 && opens && !first4.marker;
      x.label = label;
      const relative3 = context.relative && opens && same(label.point, alpha) && same(first4.point, secondAlpha);
      x.context = relative3 ? nextAlpha(label) : change ? virtual(label) : label;
      if (relative3) context.changed = true;
      if (context.raised && change && x.end === nodes.length && same(point3, alpha) && !parent.label.closed && same(parent.point, alpha) && parent.kids[0] !== x)
        x.returning = context;
      if (context.expose && change && x.end === nodes.length && same(point3, alpha))
        context.changed = x.exposed = true;
      x.role = !scaled(label) ? 0 : parent?.label === label && parent.role ? Math.min(parent.role + 1, 3) : opens ? 0 : 1;
      if (context.expose && x.role === 1 && parent?.end === nodes.length && same(parent.point, point3) && !parent.role) context.changed = x.exposed = true;
      if (context.expose && x.role === 1 && parent?.end === nodes.length && multiplies(parent.label, parent.role) && same(point3, alpha) && same(parent.kids.at(-1).point, point3)) {
        x.role = 3;
        if (x.end === nodes.length) {
          parent.args.push(one);
          context.changed = true;
        }
      }
      x.args = [];
    }
    for (let i = nodes.length - 1; i >= 0; i--) {
      const x = nodes[i], p = x.parent;
      const first4 = !p || p.kids[0] === x;
      const lastAlpha = p === nodes[0] && x.end === nodes.length && same(x.point, alpha);
      let value = argumentOf(x, first4, lastAlpha && context.raised && context);
      if (lastAlpha && (context.expose || context.relative)) {
        const last2 = rightEnd(value.kind === "projection" ? value.argument : log(value));
        if (last2.kind === "projection" && same(last2.subscript, alpha)) context.returns = true;
      }
      if (x.copies > 1n) {
        value = first4 ? add(value, times(argumentOf(x, false), natural(x.copies - 1n))) : times(value, natural(x.copies));
      }
      if (!p) return value;
      if (p.context !== p.label && x.label !== p.context && x.scope !== p) (p.outer ??= []).push(value);
      else p.args.push(value);
    }
  }
  function actual(label) {
    let current = label;
    const path = [];
    while (current.owner && !current.actual) {
      path.push(current);
      current = current.owner;
    }
    let s = current.actual ?? Omega;
    while (path.length) {
      const t = path.pop();
      s = t.actual = after(s, (t.source ?? t).point.level);
    }
    return s;
  }
  function invalid(x) {
    throw new RangeError("在当前投影层无法还原 " + print(x) + "，请检查下标或是否为闭项");
  }
  function select(root2, parent, x) {
    if (!parent || compare(x, Omega) < 0) return root2;
    let max = parent.point.level + 1;
    for (let p = parent; p; p = p.owner) {
      if (p.relative && compare(x, child(p, 1).low) >= 0 && compare(x, child(p, 1).point) < 0)
        return child(p, 1);
      if (compare(x, p.point) >= 0) {
        let lo = 0, hi = max;
        while (lo < hi) {
          const i = Math.ceil((lo + hi) / 2);
          if (compare(x, child(p, i).low) >= 0) lo = i;
          else hi = i - 1;
        }
        if (lo) return child(p, lo);
      }
      if (p.source && compare(x, p.low) >= 0) return p;
      max = (p.source ?? p).point.level;
    }
    return root2;
  }
  function unpoint(t, s) {
    if (s.level < 2 || !isOne(s.index) && s !== secondAlpha) return t;
    if (t.kind === "point" && t.level === s.level && t.index.kind === "number" && compare(t.index, one) > 0) {
      const v2 = point(s.level, predecessor(t.index));
      const z = pointAfter({ point: v2 }, 1);
      return project(z, z);
    }
    const first4 = baseOf(unit(terms(t)[0]));
    const v = first4?.kind === "projection" ? first4.subscript : first4;
    if (v?.kind !== "point" || v.level !== s.level - 1) return t;
    const prior = unit(terms(v.index)[0]);
    if (prior.kind !== "point" || prior.level !== s.level) return t;
    const a = point(v.level, add(prior, natural(2)));
    if (compare(t, a) < 0) return t;
    const next2 = point(s.level, successor(prior.index));
    const { quotient, rest: rest2 } = divide(t, a);
    if (compare(quotient, next2) >= 0 || compare(rest2, next2) >= 0) return t;
    return add(times(boundary2(next2, s.level - 1), quotient), rest2);
  }
  function unfold2(label, x) {
    if (label.relative) {
      const body2 = secondArgument(x);
      if (body2) return body2;
      const base3 = baseOf(x);
      if (base3.kind === "projection" && same(base3.subscript, virtual(label).point)) return x;
    }
    const base2 = baseOf(x), s = base2.kind === "projection" && same(base2.subscript, label.point) ? label.point : label.sub;
    if (base2.kind === "projection" && same(base2.subscript, s)) {
      let body2 = label.series ? base2.argument : unpoint(base2.argument, s);
      if (label.series && body2.kind === "point" && body2.level === 1) {
        let prior = body2;
        while (prior?.kind === "point" && prior.level < label.point.level) prior = unit(terms(prior.index)[0]);
        if (prior?.kind === "point" && prior.level === label.point.level && compare(prior, label.point) > 0 && same(body2, pointAfter({ point: prior }, 1)))
          body2 = project(body2, body2);
        else for (let j = label.point.level; j > 1; --j) {
          const sub = child(label, j);
          const baseValue = sub.series ? project(sub.sub, sub.sub) : sub.low;
          if (baseValue.kind === "projection" && same(project(s, baseValue), base2)) {
            body2 = baseValue;
            break;
          }
        }
      }
      if (!label.series && s !== label.point && body2.kind === "point") {
        for (let j = 1; j < label.point.level; j++) {
          const low = child(label, j).low;
          if (same(base2, project(s, low))) {
            body2 = low;
            break;
          }
        }
      }
      if (body2.kind === "point" && body2.level === s.level && s.level > 1 && same(body2.index, successor(s.index))) body2 = child(label, 1).low;
      return relative(label, difference(label.start, add(body2, difference(base2, log(x)))), true);
    }
    if (!same(baseOf(label.low), base2) && !isOne(label.low)) invalid(x);
    if (isOne(label.low) && base2 !== omega && !isOmega(base2)) invalid(x);
    return difference(log(label.low), log(x));
  }
  function unlift(parent, t, inside) {
    if (parent && !parent.source) {
      const higher2 = child(parent, parent.point.level + 1);
      if (isRise(higher2) && compare(t, higher2.sub) >= 0) {
        const [high2, rest22] = split2(t, higher2.sub), first4 = terms(rest22)[0];
        let z = high2;
        if (high2.kind === "point") {
          for (let j = 1; j < higher2.point.level; j++) {
            const a2 = child(higher2, j).low;
            if (a2.kind === "projection" && same(project(parent.sub, a2), project(parent.sub, high2))) {
              z = a2;
              break;
            }
          }
        }
        const extra2 = !first4 || compare(unit(first4), project(higher2.sub, z)) <= 0;
        return [extra2 ? { label: higher2, body: z, count: 1n } : void 0, rest22];
      }
    }
    if (parent?.point.level > 1 && !parent.closed && (isOne(parent.point.index) || parent.series || parent.relative)) {
      const next22 = child(parent, parent.point.level), threshold = child(next22, 2).low;
      if (next22.series && compare(t, threshold) >= 0) {
        const [hi, rest22] = split2(t, threshold);
        const a2 = terms(rest22)[0];
        const extra2 = !a2 || compare(unit(a2), boundValue(next22, hi)) <= 0;
        return [extra2 ? { label: next22, body: hi, count: 1n } : void 0, rest22];
      }
    }
    if (parent?.point.level !== 1 && !parent?.series) return [void 0, t];
    const head = unit(terms(t)[0]), next2 = child(parent, 1);
    if (compare(head, next2.point) < 0 || !parent.source && compare(head, child(parent, 2).low) >= 0) return [void 0, t];
    const [high, rest2] = split2(t, next2.point);
    const a = terms(rest2)[0];
    const extra = !a || compare(unit(a), project(next2.point, high)) <= 0;
    return [extra ? { label: next2, body: high, count: 1n } : void 0, rest2];
  }
  function restore(label, x) {
    if (!scaled(label)) return { body: unfold2(label, x), role: 0 };
    const base2 = baseOf(x), p = label.point, edge3 = boundary2(p, p.level - 1);
    const exponent2 = difference(base2, log(x));
    let t;
    if (base2.kind === "projection" && same(base2.subscript, p)) {
      if (compare(base2.argument, child(label, 1).low) >= 0) return { body: unfold2(label, x), role: 0 };
      t = base2.argument;
    } else if (base2.kind === "point" && base2.level === p.level - 1) t = times(edge3, base2.index);
    else if (base2.kind === "indexed") {
      let unit2 = base2.name === "I" ? times(edge3, edge3) : base2.name === "M" ? power(edge3, edge3) : ["OFP", "αfp"].includes(base2.name) ? times(edge3, p) : invalid(x);
      t = times(unit2, base2.index);
    } else invalid(x);
    return restoreArgument(label, t, exponent2);
  }
  function restoreArgument(label, t, exponent2) {
    const edge3 = boundary2(label.point, label.point.level - 1);
    const [major, minor] = split2(t, edge3);
    let q = difference(edge3, log(major));
    if (compare(q, edge3) >= 0) q = predecessor(q);
    const m = difference(one, q);
    const body2 = add(times(label.low, m), minor, exponent2);
    return { body: body2, role: 1 };
  }
  function rolled(label, role, x) {
    if (!label || !role) return;
    const b = role === 1 ? label.low : boundary2(label.point, label.point.level - 1);
    if (compare(x, b) < 0) return;
    const body2 = difference(b, log(x));
    if (role >= 3 && same(x, body2)) invalid(x);
    return { label, body: body2, role: Math.min(3, role + 1) };
  }
  function rebind2(x, alias) {
    if (x.kind === "sum") return join(x.terms.map((t) => rebind2(t, alias)));
    if (x.kind === "multiple") return multiple(rebind2(x.unit, alias), coefficient(x));
    if (x.kind === "power") return omegaPower(rebind2(x.exponent, alias));
    return x.kind === "point" && same(x, alias.source.point) ? alias.low : x;
  }
  function restoreReturn(label, x) {
    if (!same(label.point, alpha) || !isSuccessor(log(x))) return;
    const base2 = baseOf(x);
    if (base2.kind !== "projection") return;
    const e = virtual(label);
    if (!same(base2.subscript, e.point) && !same(base2.subscript, secondAlpha)) return;
    const prior = omegaPower(predecessor(log(x))), arg = closeAgain(prior, e.point);
    const copies = arg && repeatedSelf(arg, e.point);
    if (copies) {
      const slot = child(label, 1);
      const body2 = add(times(slot.low, difference(one, copies.quotient)), copies.rest);
      return { label: slot, body: body2, role: 0 };
    }
    if (!label.closed) return { label, body: arg ? project(e.point, arg) : prior, role: 0 };
  }
  function inverse(value, context = {}) {
    const root2 = scope(context), out = [], work = [{ body: value, depth: -1 }];
    while (work.length) {
      let { label, body: body2, depth, count, role, inside, relative: relative3, outer } = work.pop();
      if (label && !inside) {
        out.push({ depth, point: actual(label), copies: count });
      }
      if (isZero(body2)) continue;
      if (relative3) {
        const tail2 = terms(outer);
        for (let i = tail2.length - 1; i >= 0; i--) {
          const u = unit(tail2[i]), slot = select(root2, label, u);
          work.push({ label: slot, ...restore(slot, u), count: coefficient(tail2[i]), depth: depth + 1 });
        }
        label = nextAlpha(label);
        inside = true;
      }
      if (label?.point.level > 1 && !role && compare(body2, child(label, label.point.level + 1).low) >= 0)
        label = close(label);
      let [first4, t] = unlift(label, body2, inside);
      if (label?.point.level > 1 && !label.series && !first4 && !role) {
        const terms3 = terms(body2), a = terms3[0], b = baseOf(a), e = virtual(label);
        const reopened = context.expose && same(label.point, alpha) && terms3.length === 1 && isSuccessor(log(a)) && closeAgain(a, e.point);
        if (reopened && isSuccessor(reopened)) {
          const arg = endsAtBoundary(reopened) ? predecessor(reopened) : reopened;
          first4 = { label: e, body: rebind2(arg, e), inside: true };
          t = zero;
        } else if (label.sub !== label.point && compare(a, child(e, 1).point) >= 0 && compare(a, child(label, 2).low) < 0) {
          const [hi, lo] = split2(t, e.point);
          const unit2 = terms(lo)[0];
          if (unit2 && compare(unit(unit2), project(e.point, hi)) > 0 && baseOf(unit2).kind === "projection" && same(baseOf(unit2).subscript, e.point)) {
            const item = baseOf(unit2);
            first4 = { label: e, body: rebind2(add(item.argument, difference(item, log(unit2))), e), inside: true };
            t = join(terms(lo).slice(1));
          } else {
            first4 = { label: e, body: hi, inside: true };
            t = lo;
          }
        } else if (b.kind === "projection" && same(b.subscript, e.point)) {
          first4 = { label: e, body: rebind2(add(b.argument, difference(b, log(a))), e), inside: true };
          t = join(terms3.slice(1));
        }
      }
      let parts2 = terms(t);
      if (context.expose && depth > 1 && label && !role && same(label.point, alpha) && parts2.length > 1 && isOne(parts2.at(-1)) && same(baseOf(parts2.at(-2)), alphaBoundary))
        parts2 = [...parts2.slice(0, -2), times(parts2.at(-2), omega)];
      let end = parts2.length;
      if (context.expose && label && multiplies(label, role) && end > 1 && isOne(parts2[end - 1]) && same(baseOf(unit(parts2[end - 2])), alphaBoundary)) {
        const point3 = child(root2, 2);
        end--;
        while (end && same(baseOf(unit(parts2[end - 1])), alphaBoundary)) {
          const part = parts2[--end];
          work.push({ ...rolled(point3, 3, unit(part)), count: coefficient(part), depth: depth + 1 });
        }
      }
      for (let j = end - 1; j >= 0; j--) {
        const x = unit(parts2[j]), n = coefficient(parts2[j]), part = rolled(label, role, x);
        const returning = context.raised && label && !role && (first4 || j > 0) && restoreReturn(label, x);
        if (returning) {
          work.push({ ...returning, depth: depth + 1, count: n });
        } else if (inside && label?.relative && baseOf(x).kind === "projection" && same(baseOf(x).subscript, secondBoundary3)) {
          const lower2 = secondLower(label);
          work.push({ label: lower2, ...restore(lower2, x), count: n, depth: depth + 1 });
        } else if (context.expose && label && !role && same(label.point, alpha) && same(baseOf(x), alphaBoundary) && isSuccessor(log(x))) {
          work.push({ label, ...restoreArgument(label, x, zero), depth: depth + 1, count: n });
        } else if (inside && compare(x, label.point) < 0) {
          const b = baseOf(x);
          const high = label.relative && compare(b, alphaBoundary) > 0 && secondArgument(x);
          const z = high || (b.kind === "projection" && same(b.subscript, label.point) ? add(b.argument, difference(b, log(x))) : log(x));
          work.push({ label, body: z, depth: depth + 1, count: n });
        } else if (part) work.push({ ...part, count: n, depth: depth + 1 });
        else {
          const slot = select(root2, label, x);
          if (inside && label?.relative && !first4 && j === 0 && slot !== child(label, 2)) invalid(x);
          const promoted = context.relative && same(slot.point, alpha) && secondScope(x);
          const up = context.raised && label === root2 && j === end - 1 && same(slot.point, alpha) && relativeBody(x, secondAlpha);
          const restored = promoted || restore(slot, up ? project(alpha, inBeta(up, true)) : x);
          work.push({ label: slot, ...restored, count: n, depth: depth + 1 });
        }
      }
      if (first4) work.push({ ...first4, depth: first4.inside ? depth : depth + 1 });
    }
    return reassemble(out);
  }

  // ../src/Parameters.mjs
  var D2 = boundary2(alpha, 1);
  var second2 = point(2, natural(2));
  var edge2 = boundary2(second2, 1);
  var self = point(1, add(alpha, natural(2)));
  var factor = (base2, exponent2 = zero) => isZero(exponent2) ? base2 : { kind: "factor", base: base2, exponent: exponent2 };
  var call2 = (subscript, argument) => same(subscript, Omega) && isZero(argument) ? one : { kind: "projection", subscript, argument };
  var power2 = (t) => factor(one, t);
  var plain = (x) => isOmega(x) ? power2(one) : x;
  var base = (t) => t.kind === "factor" ? t.base : t;
  var exponent = (t) => t.kind === "factor" ? t.exponent : zero;
  var anchor2 = (t) => t.kind === "projection" ? t.subscript : base(t);
  function regular2(s) {
    while (s?.kind === "point") {
      const i = s.index;
      if (i.kind === "number") return !isZero(i);
      if (i.kind !== "sum" || i.terms.length !== 2) return false;
      const [p, n] = i.terms;
      if (p.kind !== "point" || p.level <= s.level || n.kind !== "number" || isZero(n)) return false;
      s = p;
    }
    return false;
  }
  function position(x, y) {
    if (x === y) return 0;
    if (isOne(x)) return isOne(y) ? 0 : -1;
    if (isOne(y)) return 1;
    if (!regular2(x) || !regular2(y)) invalid2();
    return comparePoints(x, y);
  }
  function compare3(a, b) {
    if (a === b) return 0;
    if (a === upper || b === upper) return a === upper ? 1 : -1;
    const pair = (x, y) => ({ xs: terms(x), ys: terms(y), i: 0, j: 0, m: 0n, n: 0n });
    const todo = [pair(a, b)];
    while (todo.length) {
      const q = todo.at(-1);
      const l = q.xs[q.i], r = q.ys[q.j];
      if (!l || !r) {
        if (l || r) return l ? 1 : -1;
        todo.pop();
        continue;
      }
      const m = q.m || coefficient(l), n = q.n || coefficient(r);
      const common = m < n ? m : n;
      q.m = m - common;
      q.n = n - common;
      if (!q.m) q.i++;
      if (!q.n) q.j++;
      const x = unit(l), y = unit(r);
      if (x === y) continue;
      const xc = x.kind === "projection", yc = y.kind === "projection";
      const order = position(anchor2(x), anchor2(y));
      if (order) return order;
      if (xc !== yc) return xc ? -1 : 1;
      const u = xc ? x.argument : exponent(x), v = yc ? y.argument : exponent(y);
      if (u !== v) todo.push(pair(u, v));
    }
    return 0;
  }
  function sum2(terms3) {
    const out = [];
    for (const term of terms3) for (const t of terms(term)) {
      const last2 = out.at(-1), u = unit(t);
      if (last2 && !compare3(unit(last2), u))
        out[out.length - 1] = multiple(u, coefficient(last2) + coefficient(t));
      else out.push(t);
    }
    return join(out);
  }
  function initialSuccessor(s, argument, reading) {
    if (s.kind !== "point" || s.level !== 2 || !isOne(s.index)) return argument;
    const outer = terms(argument), head = outer[0];
    if (head?.kind !== "projection" || !same(head.subscript, second2)) return argument;
    const inner = terms(head.argument), n = inner.at(-1);
    const finite = n?.kind === "number", end = inner.at(finite ? -2 : -1);
    if (!end || unit(end).kind !== "point" || !same(unit(end), edge2)) return argument;
    if (reading && !finite) invalid2();
    const count = finite ? BigInt(n.value) : 0n;
    const prefix = finite ? inner.slice(0, -1) : inner.slice();
    const copies = count + (reading ? -1n : 1n);
    if (copies) prefix.push(natural(copies));
    return join([call2(second2, join(prefix)), ...outer.slice(1)]);
  }
  var firstUnit = (x) => unit(terms(x)[0]);
  function splitMonomial(x, lift2) {
    if (x.kind !== "projection") return [base(x), exponent(x)];
    const a = terms(x.argument);
    let k = a.length;
    while (k) {
      const u = unit(a[k - 1]);
      const order = u === lift2?.slot ? compare(lift2.replacement, x.subscript) : compare3(u, x.subscript);
      if (order >= 0) break;
      k--;
    }
    if (k === a.length) return [x, zero];
    return [call2(x.subscript, join(a.slice(0, k))), join(a.slice(k))];
  }
  function removeFirst(parts2) {
    const n = coefficient(parts2[0]);
    return n === 1n ? join(parts2.slice(1)) : join([multiple(unit(parts2[0]), n - 1n), ...parts2.slice(1)]);
  }
  function countableReturn(t) {
    if (t.kind !== "projection" || !same(t.subscript, Omega)) return false;
    const p = t.argument;
    return p.kind === "projection" && p.subscript.level === 1 && same(origin(p.subscript), Omega) && p.argument.kind === "sum" && isOne(p.argument.terms.at(-1));
  }
  function coversReturn(t) {
    if (t.kind !== "projection" || !same(t.subscript, edge2)) return false;
    const todo = [];
    for (const term of terms(t.argument)) {
      const p = unit(term);
      if (p.kind === "projection" && p.subscript.level > edge2.level) todo.push(p);
    }
    while (todo.length) {
      const p = todo.pop(), parts2 = [p.argument];
      while (parts2.length) for (const term of terms(parts2.pop())) {
        const q = unit(term);
        if (q.kind === "factor") parts2.push(q.exponent);
        if (q.kind !== "projection") continue;
        if (p.subscript.level === edge2.level && q.subscript.level > edge2.level && terms(q.argument).some((u) => unit(u).kind === "projection")) return true;
        todo.push(q);
      }
    }
    return false;
  }
  function powerHead(t, lift2) {
    const raised = t.kind === "factor" && isOne(t.base);
    const x = raised ? firstUnit(t.exponent) : t;
    const [head, rest2] = splitMonomial(x, lift2);
    const scope2 = countableReturn(head) ? Omega : coversReturn(x) ? edge2 : void 0;
    if (!raised) return [head, rest2, scope2];
    if (scope2 || isOne(head)) return [one, t.exponent, scope2];
    return [head, isZero(rest2) ? removeFirst(terms(t.exponent)) : t.exponent];
  }
  function factorParts(x, lift2) {
    const parts2 = [], items = terms(x.exponent);
    let start = isOne(x.base) ? void 0 : x.base;
    if (start && same(start, edge2) && coversReturn(x.exponent))
      return [call2(after(edge2, 1), x.exponent)];
    for (let i = 0; i < items.length; i++) {
      const t = unit(items[i]), n = coefficient(items[i]);
      const [head, tail2, scope2] = powerHead(t, lift2);
      if (scope2 || isOne(head)) {
        if (start) parts2.push(start);
        if (parts2.length) parts2.push("·");
        if (scope2) {
          parts2.push(call2(scope2, items[i]));
          start = void 0;
          continue;
        }
        const small = i ? join(items.slice(i)) : x.exponent;
        if (isOne(small)) parts2.push("ω");
        else parts2.push("ω^{", small, "}");
        break;
      }
      const entry = t.kind === "factor" && isOne(t.base) && !isZero(tail2);
      const merge = start && !entry && head.kind === "point" && same(start, head);
      if (start && !merge) parts2.push(start);
      start = void 0;
      if (parts2.length) parts2.push("·");
      parts2.push(head);
      const e = isZero(tail2) ? natural(n + BigInt(!!merge)) : multiple(power2(tail2), n);
      if (!isOne(e)) parts2.push("^{", e, "}");
    }
    return parts2;
  }
  function explicit(value, slot, replacement) {
    const out = [], todo = [value], lift2 = slot && { slot, replacement };
    while (todo.length) {
      const x = todo.pop();
      if (x === slot) out.push(print(replacement));
      else if (typeof x === "string") out.push(x);
      else if (x.kind === "sum") {
        for (let i = x.terms.length - 1; i >= 0; i--) {
          todo.push(x.terms[i]);
          if (i) todo.push("+");
        }
      } else if (x.kind === "multiple") todo.push("·" + x.value, x.unit);
      else if (x.kind === "projection" && x !== upper) {
        out.push(same(x.subscript, Omega) ? "ψ(" : "ψ_{" + print(x.subscript) + "}(");
        todo.push(")", initialSuccessor(x.subscript, x.argument, false));
      } else if (x.kind === "factor") {
        const parts2 = factorParts(x, lift2);
        for (let i = parts2.length - 1; i >= 0; i--) todo.push(parts2[i]);
      } else out.push(print(x));
    }
    return out.join("");
  }
  function invalid2() {
    throw new SyntaxError("此式需要先展开投影简写");
  }
  function logarithm(t, state) {
    if (isOne(t)) return zero;
    if (t.kind === "factor") return isOne(t.base) ? t.exponent : sum2([t.base, t.exponent]);
    if (t.kind === "point") return t;
    if (t.kind === "projection") {
      if (same(t.subscript, edge2) && coversReturn(unit(t.argument))) return t.argument;
      const [head, tail2] = splitMonomial(t, state);
      return isOne(head) ? tail2 : sum2([head, tail2]);
    }
    invalid2();
  }
  function readPower(b, e, state) {
    if (isOmega(b)) return power2(e);
    if (b.kind !== "point" && b.kind !== "projection") invalid2();
    if (b.kind === "projection" && !isZero(splitMonomial(b, state)[1])) invalid2();
    state.merged = true;
    const log2 = logarithm(unit(e), state);
    const term = isZero(log2) ? b : b.kind === "point" ? factor(b, log2) : call2(b.subscript, sum2([b.argument, log2]));
    return power2(multiple(term, coefficient(e)));
  }
  function restorePower(t, state) {
    const x = unit(t), n = coefficient(t);
    if (isOne(base(x)) || x.kind === "point" && !same(x, D2)) return t;
    state.merged = true;
    const [head, tail2] = splitMonomial(x, state);
    const log2 = !isZero(tail2) && compare3(firstUnit(tail2), head) > 0 ? tail2 : sum2([head, tail2]);
    return multiple(power2(log2), n);
  }
  function readProduct(s, t, state) {
    const x = unit(t);
    if (x.kind === "projection" && same(s, second2) && same(x.subscript, after(edge2, 1)) && coversReturn(x.argument)) {
      state.merged = true;
      return multiple(factor(edge2, x.argument), coefficient(t));
    }
    if (x.kind !== "factor" || !isOne(x.base)) return t;
    const a = terms(x.exponent), h = unit(a[0]), b = base(h);
    if (b.kind !== "point" || !regular2(b)) return t;
    if (same(b, D2)) {
      if (!same(s, alpha)) return t;
      if (h !== b) invalid2();
    }
    const e = h === b ? removeFirst(a) : x.exponent;
    return multiple(factor(b, e), coefficient(t));
  }
  function readArgument(s, a, state) {
    const xs = terms(a).map((t) => readProduct(s, t, state));
    const h = xs[0];
    if (h && same(s, alpha)) {
      if (h.kind === "factor" && same(h.base, D2)) {
        xs[0] = factor(D2, sum2(terms(h.exponent).map((t) => restorePower(t, state))));
      } else if (h.kind === "projection" && (same(h.subscript, self) || same(h.subscript, second2))) {
        const b = same(h.subscript, self) ? self : edge2;
        const inner = terms(h.argument).map((t) => {
          const x = unit(t);
          if (x.kind === "projection" ? same(x.subscript, edge2) : same(base(x), b)) return t;
          return restorePower(t, state);
        });
        xs[0] = call2(h.subscript, sum2(inner));
      }
    }
    return initialSuccessor(s, join(xs), true);
  }
  function productValue(xs, leaf, state) {
    let k = xs.length, n = 1n;
    while (k > 1 && xs[k - 1].kind === "number") n *= BigInt(xs[--k].value);
    const [a, b] = xs;
    let x;
    if (k === 1) x = leaf(plain(a));
    else if (k === 2 && a.kind === "point" && isOmega(b)) x = factor(a, one);
    else if (k === 2 && a.kind === "point" && b.kind === "factor" && isOne(b.base)) x = factor(a, b.exponent);
    else {
      state.merged = true;
      const logs = [];
      for (let i = 0; i < k; i++) logs.push(logarithm(leaf(plain(xs[i])), state));
      x = power2(sum2(logs));
    }
    return n === 1n ? x : multiple(unit(x), coefficient(x) * n);
  }
  var literalOps = (leaf, state) => ({
    sum: (xs) => sum2(xs.map((x) => leaf(plain(x)))),
    project: (s, a) => call2(s, readArgument(s, leaf(plain(a)), state)),
    power: (b, e) => readPower(leaf(b), leaf(plain(e)), state),
    product: (xs) => productValue(xs, leaf, state)
  });
  function readExplicit(input, leaf = (x) => x, state = {}) {
    return plain(parse(input, literalOps(leaf, state)));
  }

  // ../src/Arguments.mjs
  var first2 = (t) => unit(terms(t)[0]);
  var same2 = (p, q) => p === q || p.kind === "point" && q.kind === "point" && !comparePoints(p, q);
  var nextSelf = after(self, 1);
  var open = (s, scope2, raised) => {
    if (!scope2) return zero;
    if (raised || s.level < scope2.level) return s;
    if (s.level === 1) return zero;
    const b = boundary2(s, s.level - 1);
    return s.level === scope2.level ? b : factor(b, one);
  };
  function group(role, head) {
    if (!head) return;
    if (role === "ordinary") {
      if (comparePoints(head, alpha) <= 0) return D2;
      if (same2(head, self)) return self;
      if (same2(head, second2)) return edge2;
    }
    if (role === "power" || role === D2) return comparePoints(head, alpha) <= 0 ? D2 : void 0;
    if (role === edge2 && comparePoints(head, second2) <= 0) return edge2;
    if (role === self && comparePoints(head, self) <= 0) return self;
  }
  function inGroup(layer, point3, outer) {
    if (!layer || comparePoints(point3, alpha) < 0) return "ordinary";
    if (same2(point3, alpha)) return outer ? "power" : D2;
    if (same2(point3, self)) return layer === edge2 ? "between" : self;
    return edge2;
  }
  function raisedUnit(x) {
    if (x.kind === "projection") return same2(x.subscript, edge2);
    if (x.kind !== "factor" || compare3(x.exponent, D2) < 0) return false;
    const h = first2(x.exponent);
    return isOne(x.base) || h.kind !== "projection" || comparePoints(h.subscript, x.base) <= 0;
  }
  function shifted(x) {
    return terms(x).some((t) => raisedUnit(unit(t)));
  }
  function lowIndex(t) {
    if (isZero(t)) return one;
    if (t.kind === "number") return successor(t);
    return t;
  }
  function alphaArgument(layer, parts2) {
    let i = 0;
    while (i < parts2.length && parts2[i].inside) i++;
    let t = sum2(parts2.slice(0, i).map((x) => x.value));
    if (shifted(t)) t = sum2([t, one]);
    const head = layer === D2 ? factor(D2, lowIndex(t)) : call2(layer === edge2 ? second2 : self, t);
    return sum2([head, ...parts2.slice(i).map((x) => x.value)]);
  }
  function component(x) {
    const { point: point3, scope: scope2, role, kids } = x;
    const body2 = () => sum2(kids.map((y) => y.value));
    if (role === "power") return power2(body2());
    if (role === "between") return call2(edge2, sum2([edge2, body2()]));
    if (role !== "ordinary") return factor(role, body2());
    if (same2(point3, alpha)) return call2(point3, x.layer ? alphaArgument(x.layer, kids) : kids.length ? body2() : factor(D2, one));
    const start = open(point3, scope2?.point, x.raised);
    return call2(point3, sum2([start, body2()]));
  }
  var parameters = (t) => evaluate(t, false);
  var powers = (t) => evaluate(t, true);
  function evaluate(t, asPowers) {
    if (isTop(t)) return upper;
    const nodes = occurrences(t);
    for (const x of nodes) {
      const p = x.parent;
      const outer = p?.role === "ordinary";
      x.role = asPowers && !p ? "power" : inGroup(p?.layer, x.point, outer);
      x.raised = p?.role === self && !p.layer && same2(x.point, nextSelf);
      x.inside = x.role !== "ordinary";
      if (x.role !== "ordinary" || same2(x.point, alpha)) x.layer = group(x.role, x.kids[0]?.point);
    }
    const roots = [];
    for (let i = nodes.length - 1; i >= 0; i--) {
      const x = nodes[i];
      x.value = multiple(component(x), x.copies);
      if (!x.parent) roots.push(x.value);
    }
    return sum2(roots.reverse());
  }
  function invalid3() {
    throw new SyntaxError("投影参数与该层的起点或幂次不符");
  }
  function stripStart(t, h) {
    if (isZero(h)) return t;
    const parts2 = terms(t);
    if (!parts2.length || compare3(parts2[0], h)) invalid3();
    return join(parts2.slice(1));
  }
  function splitAlpha(t) {
    const parts2 = terms(t), h = parts2[0];
    if (!h || coefficient(h) !== 1n) return;
    let layer, body2;
    if (h.kind === "factor" && same2(h.base, D2)) {
      layer = D2;
      body2 = h.exponent.kind === "number" ? predecessor(h.exponent) : h.exponent;
    } else if (h.kind === "projection" && (same2(h.subscript, self) || same2(h.subscript, second2))) {
      layer = same2(h.subscript, second2) ? edge2 : self;
      body2 = h.argument;
    } else return;
    if (shifted(body2)) {
      if (!isSuccessor(body2)) invalid3();
      const terms3 = terms(body2);
      body2 = sum2([...terms3.slice(0, -1), predecessor(terms3.at(-1))]);
    }
    return { layer, body: body2, tail: join(parts2.slice(1)) };
  }
  function children(role, t) {
    if (isZero(t) || role === "ordinary" || role === "between") return;
    const head = first2(t);
    if (role === edge2 && (same2(base(head), edge2) || head.kind === "projection" && same2(head.subscript, edge2))) return edge2;
    if (role === self && same2(base(head), self)) return self;
    if (same2(base(head), D2)) return D2;
  }
  function member(x, layer, outer) {
    if (layer) {
      if (outer && (isOne(x) || x.kind === "factor" && isOne(x.base)))
        return { point: alpha, body: exponent(x), role: "power" };
      if (!outer && same2(base(x), D2)) return { point: alpha, body: exponent(x), role: D2 };
      if (layer !== D2 && same2(base(x), layer))
        return { point: layer === edge2 ? second2 : self, body: exponent(x), role: layer };
      if (layer === edge2 && x.kind === "projection" && same2(x.subscript, edge2))
        return { point: self, body: stripStart(x.argument, edge2), role: "between" };
    }
    if (isOne(x)) return { point: Omega, body: zero, role: "ordinary" };
    if (x.kind !== "projection") invalid3();
    return { point: x.subscript, body: x.argument, role: "ordinary" };
  }
  var fromParameters = (value) => decode2(value, false);
  var fromPowers = (value) => decode2(value, true);
  function decode2(value, asPowers) {
    if (isTop(value)) return upper;
    const roots = [], work = [];
    function push(t, parent, layer, outer) {
      const parts2 = terms(t);
      for (let i = parts2.length - 1; i >= 0; i--) {
        const x = member(unit(parts2[i]), layer, outer);
        work.push({ ...x, parent, n: coefficient(parts2[i]) });
      }
    }
    if (asPowers) push(value, { point: Omega, args: roots }, D2, true);
    else push(value);
    while (work.length) {
      const x = work.pop(), { point: s, role, parent } = x;
      if (x.args) {
        const parts2 = parent?.args ?? roots, u = apply(s, join(x.args));
        if (parts2.length && compare2(unit(parts2.at(-1)), u) < 0) invalid3();
        append2(parts2, multiple(u, x.n));
        continue;
      }
      const scope2 = scopeBelow(parent, s);
      const expected = scope2 ? after(scope2.point, s.level) : Omega;
      if (comparePoints(expected, s)) invalid3();
      x.scope = scope2;
      x.args = [];
      work.push(x);
      let body2 = x.body;
      if (role === "ordinary") {
        if (same2(s, alpha)) {
          const g = splitAlpha(body2);
          if (g) {
            push(g.tail, x);
            push(g.body, x, g.layer, true);
            continue;
          }
        } else {
          const raised = parent?.role === self && same2(s, nextSelf);
          body2 = stripStart(body2, open(s, scope2?.point, raised));
        }
      }
      push(body2, x, children(role, body2), false);
    }
    return join(roots);
  }

  // ../src/Returns.mjs
  var lower = after(Omega, 1);
  var last = (t) => unit(terms(t).at(-1));
  var point2 = (t, s) => t.kind === "projected" && !comparePoints(t.subscript, s);
  function replaceIndex(x, replacement, read, closing = false) {
    const trail = [];
    let v = x, inPower = false;
    while (true) {
      if (closing && read && same(unit(v), alpha)) {
        replacement = add(multiple(alpha, coefficient(v) - 1n), replacement);
        break;
      }
      if (closing && !inPower && principal2(v, second2)) return;
      if (v.kind === "sum") {
        trail.push(v);
        v = v.terms.at(-1);
      } else if (closing && v.kind === "multiple") {
        trail.push(v);
        v = unit(v);
      } else if (v.kind === "power") {
        inPower = true;
        trail.push(v);
        v = v.exponent;
      } else if (v.kind === "projection") {
        trail.push(v);
        v = v.argument;
      } else if (v.kind === "point" && (v.level === 1 || closing && v.level === 2) || v.kind === "indexed") {
        if (read ? !closing && compare(v, Omega) > 0 && compare(v, D2) < 0 : same(v, Omega)) break;
        if (v.kind === "indexed" && !closing) return;
        trail.push(v);
        v = v.index;
      } else return;
    }
    const original = v;
    v = replacement;
    while (trail.length) {
      const a = trail.pop();
      if (a.kind === "point") v = point(a.level, v);
      else if (a.kind === "indexed") v = indexed(a.name, v);
      else if (a.kind === "multiple" && closing && !read) v = times(v, natural(coefficient(a)));
      else if (a.kind === "multiple") v = add(multiple(unit(a), coefficient(a) - 1n), v);
      else if (a.kind === "power") v = omegaPower(v);
      else if (a.kind === "projection") v = closing ? scopedProject(a.subscript, v) : project(a.subscript, v);
      else v = add(...a.terms.slice(0, -1), v);
    }
    return { value: v, original };
  }
  function openEnd(body2) {
    if (isZero(body2)) return false;
    let t = last(body2);
    if (!point2(t, alpha)) return false;
    while (!isZero(body(t))) {
      t = last(body(t));
      if (atStart(name(t))) return false;
    }
    return point2(t, lower);
  }
  function iterate2(limit, n, variant) {
    if (isOmega(n)) return limit;
    const index2 = Number(n.value) - 1;
    if (index2 > 4294967295) throw new RangeError("展开 Ω 下标所需的作用域数超过 JS 数组长度");
    return fundamental2(limit, index2, variant);
  }
  function readLifted(x, read) {
    const product2 = readProduct2(x, read);
    if (product2) return product2;
    const outer = principal2(x, Omega) && x.argument.kind === "power" && baseOf(x.argument);
    const shift = outer && principal2(outer, alpha) && difference(outer, log(x.argument));
    const finite = shift?.kind === "number" ? shift : zero;
    const closed2 = replaceIndex(isZero(finite) ? x : collapse2(Omega, outer), Omega, true, true);
    if (closed2) {
      const u = fromParameters(read(closed2.value));
      if (highArgument(u) && openEnd(u.argument) && !point2(last(u.argument.argument), lower))
        return parameters(root(sum([u.argument.argument, successor(finite)])));
    }
    const cut2 = replaceIndex(x, Omega, true);
    if (!cut2) return;
    const original = cut2.original, stem = read(cut2.value);
    if (original.kind === "point" && (original.index.kind === "number" || isOmega(original.index)))
      return liftedValue(stem, original.index);
    const term = fromParameters(stem);
    if (!point2(term, Omega) || !openEnd(term.argument)) return;
    const follow = fromParameters(read(project(Omega, original)));
    if (point2(follow, Omega) && point2(follow.argument, alpha) && compare2(follow.argument, last(term.argument)) <= 0)
      return parameters(apply(Omega, sum([term.argument, follow.argument])));
  }
  function liftedValue(value, index2) {
    const term = fromParameters(value);
    if (!point2(term, Omega) || !openEnd(term.argument)) return;
    const limit = apply(Omega, sum([term.argument, apply(alpha)]));
    return parameters(iterate2(limit, index2));
  }
  function repeated(x, inside = false) {
    if (point2(x, alpha) && isZero(x.argument)) return omega;
    let base2 = Omega, n = 1;
    while (point2(x, after(base2, 1)) && !isZero(x.argument)) {
      base2 = x.subscript;
      x = last(x.argument);
      n++;
      if (inside) {
        if (!point2(x, alpha) || isZero(x.argument)) return;
        x = last(x.argument);
      }
    }
    if (n > 1) return natural(n);
  }
  function liftedContext(term) {
    if (!point2(term, Omega)) return;
    const xs = terms(term.argument);
    if (xs.length < 2) return;
    const end = unit(xs.at(-1)), copies = coefficient(xs.at(-1));
    if (copies > 1n && (!point2(end, alpha) || isZero(end.argument))) return;
    const n = repeated(end);
    if (!n && !point2(end, alpha)) return;
    const body2 = join(xs.slice(0, -1));
    if (!openEnd(body2)) return;
    return { stem: apply(Omega, body2), index: n, follow: n ? void 0 : apply(Omega, end), copies };
  }
  function writeLifted(original, index2, follow, copies = 1n) {
    if (index2) return replaceIndex(original, point(1, index2), false)?.value;
    if (!principal2(follow, Omega)) return;
    if (!principal2(original, Omega) || copies === 1n && coefficient(original.argument) === 1n)
      return replaceIndex(original, follow.argument, false)?.value;
    const lead = unit(original.argument);
    const joined = replaceIndex(lead, follow.argument, false)?.value;
    if (!joined) return;
    const value = add(multiple(joined, coefficient(original.argument)), multiple(follow.argument, copies - 1n));
    return collapse2(Omega, value);
  }
  function liftedLeaf(value) {
    const stack = [value];
    while (stack.length) {
      const x = unit(stack.pop());
      if (x.kind === "sum") stack.push(...x.terms);
      else if (x.kind === "factor") stack.push(x.exponent);
      else if (x.kind === "projection") {
        if (same(x.subscript, lower) && isZero(x.argument)) return x;
        stack.push(x.argument);
      }
    }
  }
  function readLiftedFull(text, writtenOut2, reading = {}) {
    let slot, index2;
    const v = readExplicit(text, (x) => {
      if (x.kind !== "point" || x.level !== 1 || !(isOmega(x.index) || x.index.kind === "number" && !isOne(x.index))) return x;
      if (slot) return x;
      index2 = x.index;
      reading.replacement = x;
      return reading.slot = slot = call2(lower, zero);
    }, reading);
    if (slot && writtenOut2(v) && slot === liftedLeaf(v)) return liftedValue(v, index2);
    if (!slot) return v;
  }
  var root = (a) => apply(Omega, apply(alpha, a));
  var principal2 = (x, s) => x.kind === "projection" && same(x.subscript, s);
  var aboveSecond = (t) => point2(t, second2) && !isZero(t.argument) && comparePoints(name(unit(exposed(t)[0])), second2) > 0;
  var lastScale = power(edge2, edge2);
  var afterScale = times(lastScale, second2);
  function higher(x) {
    if (!x) return false;
    const t = unit(x);
    if (name(t).level > alpha.level || aboveSecond(t)) return true;
    if (!point2(t, second2) || isZero(t.argument)) return false;
    const start = unit(exposed(t)[0]);
    if (!point2(start, second2) || isZero(start.argument)) return false;
    const value = factorValue(t, second2, void 0, false);
    return !!value && compare(value, afterScale) >= 0;
  }
  var exposed = (x) => terms(body(x));
  var collapse2 = (s, a) => ({ kind: "projection", subscript: s, argument: a });
  function highArgument(term) {
    if (!point2(term, Omega) || !point2(term.argument, alpha)) return;
    const parts2 = exposed(term.argument);
    if (parts2.length && comparePoints(name(unit(parts2[0])), alpha) > 0) return parts2;
  }
  function writeProduct(term, render2) {
    const parts2 = highArgument(term);
    if (!parts2 || parts2.length < 2) return;
    const tail2 = parts2.at(-1), finite = tail2.kind === "number" ? tail2 : zero;
    const body2 = isZero(finite) ? parts2 : parts2.slice(0, -1);
    const part = body2.at(-1), slot = unit(part);
    if (!point2(slot, lower)) {
      if (isZero(finite) || !openEnd(apply(alpha, join(body2)))) return;
      const stem2 = render2(root(join(body2)));
      const closed2 = replaceIndex(stem2, alpha, false, true)?.value;
      if (!closed2 || isOne(finite)) return closed2;
      if (principal2(closed2, Omega))
        return collapse2(Omega, times(closed2.argument, omegaPower(predecessor(finite))));
      return;
    }
    const copies = coefficient(part), arg = slot.argument;
    if (isZero(arg) && copies === 1n && isZero(finite)) return;
    if (!isZero(arg) && (copies !== 1n || !isZero(finite))) return;
    const prefix = join(body2.slice(0, -1));
    let stem = render2(root(prefix));
    if (!point2(last(prefix), lower) && openEnd(apply(alpha, prefix)))
      stem = replaceIndex(stem, alpha, false, true)?.value ?? stem;
    if (!principal2(stem, Omega) || !principal2(stem.argument, alpha)) return;
    const b = stem.argument;
    let y;
    if (isZero(arg)) y = isZero(finite) ? times(power(b, natural(copies)), Omega) : times(power(b, natural(copies + 1n)), omegaPower(finite));
    else if (isOne(arg)) y = power(b, omega);
    else if (point2(arg, lower) && isZero(arg.argument)) y = power(b, Omega);
    else if (point2(arg, after(lower, 1)) && isZero(arg.argument)) y = collapse2(alpha, add(b.argument, D2));
    else if (point2(arg, alpha) && isZero(arg.argument)) y = collapse2(alpha, add(b.argument, times(D2, omega)));
    if (y) return collapse2(Omega, y);
  }
  function readProduct2(x, read) {
    if (!principal2(x, Omega)) return;
    const y = unit(x.argument), b = baseOf(y);
    if (!principal2(b, alpha)) return;
    const exp = terms(log(y)), lead = exp[0];
    let stem = b, tail2, follow;
    if (principal2(y, alpha)) {
      const ts = terms(y.argument), last2 = ts.at(-1);
      if (ts.length < 2 || same(ts[0], self)) return;
      if (same(last2, D2) || same(last2, alpha)) tail2 = apply(lower, apply(after(lower, 1)));
      else if (same(last2, times(D2, omega))) {
        if (compare(ts[0], self) < 0) return;
        const branch = readHead(unit(ts.at(-2)));
        if (branch && endsAtAlpha(branch)) return;
        tail2 = apply(lower, apply(alpha));
      } else return;
      stem = project(alpha, join(ts.slice(0, -1)));
    } else if (same(y, power(b, omega))) tail2 = apply(lower, one);
    else if (same(y, power(b, Omega))) tail2 = apply(lower, apply(lower));
    else if (same(unit(lead), b)) {
      const n = coefficient(lead), end = exp[1];
      if (exp.length === 1 && n >= 2n) {
        tail2 = multiple(apply(lower), n - 1n);
        follow = b;
      } else if (exp.length === 2 && n > 1n && end.kind === "number")
        tail2 = sum([multiple(apply(lower), n - 1n), end]);
      else if (exp.length === 2 && n > 1n && same(end, Omega))
        tail2 = multiple(apply(lower), n);
      else if (exp.length === 2 && n === 1n && principal2(end, alpha) && compare(end.argument, self) >= 0) {
        tail2 = apply(lower);
        follow = end;
      }
    }
    const copies = coefficient(x.argument);
    if (!tail2 || copies > 1n && follow !== stem) return;
    const closed2 = project(Omega, stem);
    const cut2 = replaceIndex(closed2, Omega, true);
    if (cut2?.original.kind === "point" && isOmega(cut2.original.index) && liftedValue(read(cut2.value), cut2.original.index)) return;
    const start = fromParameters(read(closed2));
    if (!highArgument(start)) return;
    const body2 = apply(alpha, sum([start.argument.argument, tail2]));
    if (!follow) return parameters(apply(Omega, body2));
    let next2 = follow === stem ? start : fromParameters(read(project(Omega, follow)));
    if (point2(next2, Omega) && point2(next2.argument, alpha) && openEnd(next2.argument) && replaceIndex(follow, Omega, true, true))
      next2 = root(sum([next2.argument.argument, one]));
    if (point2(next2, Omega) && point2(next2.argument, alpha) && compare2(next2.argument, body2) <= 0)
      return parameters(apply(Omega, sum([multiple(body2, copies), next2.argument])));
  }
  function alphaBody(x) {
    if (!principal2(x, Omega) || isZero(x.argument)) return;
    const y = x.argument, b = baseOf(y);
    if (principal2(b, alpha)) return add(b.argument, difference(b, log(y)));
  }
  function closesDigit(t) {
    const a = terms(t);
    if (!a.length) return false;
    let v = unit(a.at(-1));
    if (isZero(body(v))) {
      if (a.length === 1) return false;
      v = unit(a.at(-2));
    }
    return endsAtAlpha(v);
  }
  function scalar(v) {
    return add(...terms(v).map((t) => {
      const x = unit(t);
      let a = x;
      if (x.kind === "factor") a = times(x.base, omegaPower(scalar(x.exponent)));
      else if (x.kind === "projection") {
        if (principal2(x, self) && x.argument.kind === "point" && same(x.argument, self))
          a = project(second2, second2);
        else if (principal2(x, alpha) && x.argument.kind === "factor" && same(x.argument.base, D2) && isOne(x.argument.exponent)) a = D2;
        else {
          a = project(x.subscript, scalar(x.argument));
          if (x.subscript.level > alpha.level) a = project(second2, a);
        }
      }
      return multiple(a, coefficient(t));
    }));
  }
  var beta2 = first(3);
  var initial2 = point(2, omega);
  var nextSelf2 = after(self, 1);
  var at2 = (s, t) => !comparePoints(s, t);
  function weight(s, origin2) {
    if (atStart(s)) return one;
    if (at2(s, lower)) return Omega;
    if (at2(s, alpha)) return D2;
    if (at2(s, self)) return second2;
    if (at2(s, second2)) return boundary2(origin2, 1);
    if (same(origin2, second2)) {
      if (s.level === 2 && s.index.kind === "number") return boundary2(s, 1);
      const anchor3 = anchor(s);
      if (anchor3?.level === 2 && at2(s, after(anchor3, 1))) return after(anchor3, 2);
    }
  }
  function source(base2, origin2) {
    if (isOmega(base2)) return Omega;
    if (same(base2, Omega)) return lower;
    if (same(base2, D2)) return alpha;
    if (same(base2, second2)) return self;
    if (same(base2, boundary2(origin2, 1))) return second2;
    if (same(origin2, second2) && base2.kind === "point") {
      const t = base2.level === 1 ? anchor(base2) : base2;
      if (t?.level !== 2 || t.index.kind !== "number" || compare(t, third) < 0) return;
      if (base2.level === 1 && same(base2, boundary2(t, 1))) return t;
      if (base2.level === 2) return after(point(2, predecessor(t.index)), 1);
    }
  }
  var third = after(second2, 2);
  var nested = { slot: after(second2, 1) };
  var afterOrigin = (origin2) => same(origin2, second2) ? third : point(1, add(origin2, natural(2)));
  function raisedFactor(x, origin2) {
    const s = name(x);
    if (!at2(s, alpha) && !at2(s, second2)) return;
    const anchor3 = at2(s, alpha) ? alpha : origin2;
    if (point2(x.argument, beta2)) {
      const arg = headValue(x.argument);
      if (!arg) return;
      if (compare(anchor3, initial2) < 0) return project(after(s, 2), arg);
      if (arg.kind === "point" && arg.level === 2) return point(2, add(anchor3.index, arg.index));
      return;
    }
    let y = x, n = 1;
    while (point2(y.argument, after(y.subscript, 2))) {
      y = y.argument;
      n++;
    }
    if (n > 1 && isZero(y.argument)) return point(1, add(anchor3, natural(n)));
    if (point2(y.argument, after(y.subscript, 1)) && isZero(y.argument.argument)) {
      if (n === 1 && at2(s, alpha)) return project(second2, second2);
      if (n === 1 && same(anchor3, second2)) return project(third, third);
      if (compare(anchor3, initial2) >= 0) return point(2, add(anchor3.index, natural(n)));
      const u = point(1, add(anchor3, natural(n + 1)));
      return project(u, u);
    }
  }
  function readRise(x, origin2) {
    if (x.kind === "projection" && compare(x.argument, initial2) >= 0 && (principal2(x, second2) || principal2(x, third) && same(origin2, second2))) {
      const arg = readHead(x.argument);
      if (arg && point2(arg, beta2)) return apply(principal2(x, second2) ? alpha : second2, arg);
    }
    if (x.kind !== "point") return;
    if (x.level === 2 && x.index.kind === "multiple" && compare(origin2, initial2) >= 0 && same(unit(x.index), origin2.index)) {
      const inner = point(2, difference(origin2.index, x.index));
      const arg = readHead(inner);
      if (arg && point2(arg, beta2)) return apply(second2, arg);
      return;
    }
    if (x.index.kind !== "sum") return;
    const [base2, offset2] = x.index.terms;
    if (x.index.terms.length !== 2 || offset2.kind !== "number") return;
    const def = x.level === 1 && same(base2, alpha) ? alpha : x.level === 1 && same(base2, origin2) || x.level === 2 && compare(origin2, initial2) >= 0 && same(base2, origin2.index) ? second2 : void 0;
    if (!def || x.level === 1 && isOne(offset2)) return;
    const n = Number(offset2.value);
    if (n > 4294967295) throw new RangeError("展开 Ω 下标所需的作用域数超过 JS 数组长度");
    const top = n + Number(def.index.value) - 1;
    const end = point(2, natural(top));
    let y = apply(end, x.level === 1 ? zero : apply(after(end, 1)));
    for (let i = top - 1; i >= def.index.value; i--) y = apply(point(2, natural(i)), y);
    return y;
  }
  function factorValue(x, origin2, scope2, final = true) {
    if (point2(x, beta2)) return headValue(x, scope2, final);
    const raised = raisedFactor(x, origin2);
    if (raised) return raised;
    const s = name(x), arg = body(x);
    let base2 = scope2?.marker && at2(s, scope2.marker) ? boundary2(origin2, 1) : weight(s, origin2);
    if (scope2?.current && !anchor(scope2.current)) {
      if (at2(s, scope2.next)) {
        if (final && isZero(arg)) {
          scope2.used = true;
          return collapse2(alpha, scope2.entry);
        }
        base2 = alpha;
      }
      if (at2(s, scope2.current)) {
        if (isZero(arg)) return Omega;
        if (point2(arg, alpha)) {
          const body2 = prefixValue(arg.argument, scope2);
          if (body2) return project(alpha, body2);
        }
      }
    } else if (!scope2?.current && at2(s, lower) && (!final || !isZero(arg))) base2 = alpha;
    if (!base2) return;
    if (!isZero(arg) && arg.kind === "projected" && isZero(arg.argument) && point2(arg, after(s, 1))) {
      if (at2(s, self)) return scope2 === nested ? project(edge2, edge2) : boundary2(origin2, 1);
      if (same(base2, alpha)) return project(D2, D2);
    }
    const power3 = factorExponent(exposed(x), origin2, scope2, final, s);
    if (power3) return times(base2, omegaPower(power3));
  }
  function factorExponent(parts2, origin2, scope2, final, parent) {
    const out = [];
    for (let i = 0; i < parts2.length; i++) {
      const part = parts2[i], child2 = unit(part), n = coefficient(part);
      if (parent && comparePoints(name(child2), parent) > 0) return;
      const open2 = final && i + 1 === parts2.length;
      const value = factorValue(child2, origin2, scope2, open2);
      if (!value) return;
      if (open2 && n > 1n && point2(child2, scope2?.next ?? lower) && isZero(child2.argument))
        out.push(multiple(alpha, n - 1n), value);
      else out.push(multiple(value, n));
    }
    return add(...out);
  }
  function readFactor(x, origin2, scope2) {
    const rise = readRise(x, origin2);
    if (rise) return rise;
    const base2 = baseOf(x);
    let s = scope2?.marker && same(base2, boundary2(origin2, 1)) ? scope2.marker : source(base2, origin2);
    const local = scope2?.current && !anchor(scope2.current);
    if (same(base2, alpha)) s = local ? scope2.next : lower;
    if (local) {
      if (same(base2, Omega)) s = scope2.current;
      if (principal2(x, alpha)) {
        if (compare(x.argument, scope2.entry) >= 0) {
          if (scope2.used) return;
          const follow = difference(scope2.entry, x.argument);
          if (!isZero(follow)) scope2.follow = follow;
          scope2.used = true;
          return apply(scope2.next);
        }
        const body2 = readPrefix(x.argument, void 0, scope2);
        if (body2) return apply(scope2.current, apply(alpha, body2));
      }
    }
    if (x.kind === "projection" && same(x.subscript, x.argument)) {
      const bound = x.subscript;
      const parent = scope2 === nested && same(bound, edge2) ? self : same(bound, D2) ? local ? scope2.next : lower : same(bound, second2) ? alpha : same(bound, afterOrigin(origin2)) ? second2 : void 0;
      if (parent) return apply(parent, apply(after(parent, 1)));
    }
    if (!s && base2.kind === "point" && base2.level === 2 && compare(base2, initial2) >= 0)
      return readHead(x, scope2);
    if (!s) return;
    const exponent2 = atStart(s) ? log(x) : difference(base2, log(x));
    const children2 = [];
    for (const part of terms(exponent2)) {
      const y = readFactor(unit(part), origin2, scope2);
      if (!y || comparePoints(name(y), s) > 0) return;
      children2.push(multiple(y, coefficient(part)));
    }
    return apply(s, sum(children2));
  }
  function readHigherPoint(x, scope2) {
    let base2 = baseOf(x);
    const owner = base2.kind === "point" && base2.level === 1 && anchor(base2);
    if (owner?.level === 2 && owner.index.kind === "number" && !isOne(owner.index) && same(base2, after(owner, 1))) {
      const power3 = difference(base2, log(x));
      base2 = boundary2(after(owner, 2), 1);
      x = times(base2, omegaPower(power3));
    }
    const s = source(base2, second2);
    if (!s || comparePoints(s, second2) <= 0) return;
    const p = difference(base2, log(x));
    let t;
    if (s.level === 1 && !isZero(p) && compare(p, base2) < 0) {
      const extra = readFactors(p, second2, scope2);
      if (!extra) return;
      t = sum([apply(s), extra]);
    } else t = readFactor(x, second2, scope2);
    if (!t) return;
    const anchor3 = anchor(s) ?? point(2, predecessor(s.index));
    for (let n = BigInt(anchor3.index.value); n > 1n; n--) t = apply(point(2, natural(n)), t);
    return t;
  }
  var seriesEdge = boundary2(beta2, 2);
  var seriesLow = boundary2(beta2, 1);
  var seriesSelf = after(seriesLow, 1);
  var seriesFixed = times(seriesEdge, beta2);
  var insideBeta = (x) => point2(x, beta2) && !isZero(x.argument);
  var startsHigherBeta = (x) => insideBeta(x) && comparePoints(name(unit(exposed(x)[0])), beta2) > 0;
  var leafOf = (t) => {
    while (!isZero(body(t))) t = last(body(t));
    return t;
  };
  var secondBeta = after(beta2, 3);
  var gamma = after(beta2, 4);
  var betaLimit = point(3, omega);
  function seriesWeight(s) {
    const owner = s.level === 1 ? anchor(s) : s;
    const above = owner && anchor(owner);
    if (s.level === 3 && s.index.kind === "number" && !isOne(s.index)) return boundary2(s, 2);
    if (above?.level === 3 && above.index.kind === "number") return stepWeight(s, above, after(above, 3));
  }
  function seriesSource(b) {
    if (b.kind !== "point") return;
    const bound = b.level === 3 ? b : anchor(b);
    if (bound?.level !== 3) return;
    if (compare(bound, betaLimit) >= 0) {
      const exponent2 = log(bound.index);
      if (exponent2.kind !== "number" || isZero(exponent2) || !same(unit(bound.index), omegaPower(exponent2))) return;
      const body2 = multiple(apply(gamma), coefficient(exponent2) - 1n);
      if (b !== bound && !same(b, boundary2(bound, b.level))) return;
      const count = coefficient(bound.index) - 1n;
      const tail2 = count ? apply(secondBeta, multiple(apply(gamma, body2), count)) : b === bound ? zero : apply(after(beta2, b.level + 1));
      if (count && b !== bound) return;
      return { owner: beta2, s: gamma, prefix: sum([body2, tail2]) };
    }
    if (bound.index.kind !== "number" || isOne(bound.index)) return;
    const owner = point(3, predecessor(bound.index));
    const s = after(owner, b.level === 3 ? 1 : b.level + 1);
    if (same(b, seriesWeight(s))) return { owner, s };
  }
  function seriesHead(parts2) {
    let owner = beta2, copies = 1n;
    while (parts2.length === 1) {
      const step = unit(parts2[0]);
      if (!point2(step, after(owner, 3)) || isZero(step.argument)) break;
      const next2 = exposed(step);
      if (comparePoints(name(unit(next2[0])), step.subscript) <= 0) break;
      if (copies === 1n) copies = coefficient(parts2[0]);
      owner = step.subscript;
      parts2 = next2;
    }
    return { upper: parts2, owner, copies };
  }
  var thirdEdge = boundary2(third, 1);
  function upperEdge(b, shifted2 = false) {
    if (b.kind !== "point" || b.level !== 1) return false;
    const host = anchor(b);
    return host?.level === 2 && (host.index.kind === "number" || shifted2 && isSuccessor(host.index)) && compare(host, third) >= 0 && same(b, boundary2(host, 1));
  }
  function scopedProject(s, a) {
    if (s.kind !== "point") return project(s, a);
    if (same(s, alpha) && principal2(a, beta2)) {
      const end = unit(terms(a.argument).at(-1) ?? zero);
      if (end.kind === "power" && compare(baseOf(end), secondBeta) >= 0 && same(unit(terms(end.exponent).at(-1)), seriesEdge)) return collapse2(s, a);
    }
    if (same(s, alpha) && a.kind === "projection" && same(a.subscript, a.argument)) {
      const folded = foldedPower(a.subscript);
      if (folded) return project(s, project(second2, folded));
    }
    if (s.level === 4) {
      if (!(same(s, gamma) || same(s, nextGamma)) || compare(a, nextGamma) < 0) return project(s, a);
    } else if (s.level === 2) {
      if (!((same(s, alpha) || same(s, second2)) && upperEdge(baseOf(unit(terms(a)[0] ?? zero)), true) || (same(s, third) || movable(s) && isSuccessor(s.index)) && compare(a, s) >= 0)) return project(s, a);
    } else if (s.level !== 3 || !(same(s, beta2) || same(s, secondBeta))) return project(s, a);
    else if (compare(a, secondBeta) < 0) {
      if (!same(s, beta2) || a.kind !== "sum" || compare(a.terms[0], seriesFixed) < 0) return project(s, a);
      const tail2 = baseOf(unit(a.terms[1]));
      if (!same(tail2, beta2) && !same(tail2, seriesEdge) && !(same(tail2, seriesLow) && a.terms.length > 2)) return project(s, a);
    }
    const parts2 = terms(a);
    let i = parts2.length;
    while (i && compare(parts2[i - 1], s) < 0) i--;
    return times(collapse2(s, join(parts2.slice(0, i))), omegaPower(join(parts2.slice(i))));
  }
  var movable = (a) => a.kind === "point" && a.level === 2 && compare(a, initial2) >= 0;
  var relative2 = (a, offset2) => point(2, add(a.index, natural(offset2)));
  var nextIndex = (a) => relative2(a, 1);
  function indexWeight(s, origin2, owner = second2) {
    const host = s.level === 2 ? s : anchor(s);
    if (host?.level !== 2 || host.index.kind !== "number" || compare(host, owner) < 0) return;
    const n = BigInt(host.index.value) - BigInt(owner.index.value);
    if (s.level === 2) return boundary2(relative2(origin2, n), 1);
    if (at2(s, after(host, 1))) return relative2(origin2, n + 1n);
  }
  function indexSum(parts2, origin2, final, link, owner) {
    const result = [];
    for (let i = 0; i < parts2.length; i++) {
      const x = unit(parts2[i]), s = name(x), end = i + 1 === parts2.length;
      if (comparePoints(s, owner) <= 0) {
        const low = seriesExponent(parts2.slice(i), origin2, void 0, final, link, true);
        if (!low) return;
        result.push(low);
        break;
      }
      const weight2 = indexWeight(s, origin2, owner);
      if (!weight2) return;
      const children2 = exposed(x);
      const e = indexSum(children2, origin2, final && end, end ? link : void 0, owner);
      if (!e) return;
      const value = children2.length && comparePoints(name(unit(children2[0])), s) > 0 ? e : times(weight2, omegaPower(e));
      result.push(multiple(value, coefficient(parts2[i])));
    }
    return add(...result);
  }
  var atIndex = (origin2, owner = second2) => ({ owner, slot: after(owner, 1), anchor: origin2, upper: nextIndex(origin2) });
  function offsetPoint(origin2, x) {
    return point(2, add(origin2.index, x.index));
  }
  function nestedIndex(x, origin2) {
    for (; ; ) {
      const owner = x.subscript, child2 = x.argument;
      if (isZero(child2)) return boundary2(origin2, 1);
      if (point2(child2, after(owner, 1)) && isZero(child2.argument)) return nextIndex(origin2);
      const next2 = after(owner, 2);
      if (point2(child2, next2)) {
        origin2 = nextIndex(origin2);
        x = child2;
      } else if (point2(child2, beta2)) {
        const parts2 = exposed(child2), entry = seriesStart(parts2);
        if (!entry || !movable(entry.base)) return;
        origin2 = offsetPoint(origin2, entry.base);
        if (entry.i === parts2.length) return origin2;
        if (entry.i + 1 !== parts2.length || !point2(parts2[entry.i], next2)) return;
        x = parts2[entry.i];
      } else return;
    }
  }
  function returnAt(previous, value, bound) {
    if (compare(value, add(...previous, bound)) < 0) return scopedProject(bound, value);
    previous.length = 0;
    return value;
  }
  function innerIndex(x, owner, origin2, previous, final, link) {
    if (!previous?.length || !x || !point2(x, owner) || isZero(x.argument) || comparePoints(name(unit(exposed(x)[0])), owner) <= 0) return;
    const upper2 = nextIndex(origin2);
    if (compare(firstIndex(previous[0]), upper2) <= 0) return;
    const value = raisedSum(exposed(x), origin2, final, link, owner);
    if (value) return returnAt(previous, value, upper2);
  }
  function raisedSum(parts2, origin2, final, link, owner = second2) {
    const scope2 = atIndex(origin2, owner), out = [];
    let consumed = false;
    for (let i = 0; i < parts2.length; i++) {
      const t = parts2[i], x = unit(t), n = coefficient(t) - BigInt(consumed);
      consumed = false;
      if (!n) continue;
      if (!point2(x, beta2)) {
        const rest2 = i + 1 === parts2.length && n === 1n && innerIndex(x, after(owner, 2), scope2.upper, out, final, link) || indexSum(parts2.slice(i), origin2, final, link, owner);
        if (!rest2) return;
        out.push(rest2);
        break;
      }
      const end = i + 1 === parts2.length;
      const slot = end ? link : point2(leafOf(x), self) ? { value: origin2 } : followingPoint(x, unit(parts2[i + 1]), scope2);
      const value = betaValue(x, scope2, final && end, slot, n === 1n ? out : void 0);
      if (!value) return;
      if (n > 1n && (point2(leafOf(x), scope2.slot) || point2(leafOf(x), self))) {
        const earlier2 = betaValue(x, scope2, false, point2(leafOf(x), self) ? { value: origin2 } : followingPoint(x, x, scope2));
        if (!earlier2) return;
        out.push(multiple(earlier2, n - 1n), value);
      } else out.push(multiple(value, n));
      consumed = slot?.used && slot.whole || false;
    }
    return add(...out);
  }
  function indexFactor(x, origin2, final, link, level) {
    const parts2 = exposed(x), upper2 = nextIndex(origin2);
    let k = 0;
    while (k < parts2.length && comparePoints(name(unit(parts2[k])), second2) > 0) k++;
    const low = seriesExponent(parts2.slice(k), origin2, void 0, final, link, true);
    if (!low) return;
    if (!k) return times(boundary2(origin2, 1), omegaPower(low));
    const high = raisedSum(parts2.slice(0, k), origin2, final && k === parts2.length, k === parts2.length ? link : void 0);
    if (!high) return;
    if (level?.inside) return add(high, low);
    const boundary3 = boundary2(upper2, 1);
    if (compare(high, boundary3) >= 0 && compare(high, times(boundary3, upper2)) < 0)
      return times(project(upper2, high), omegaPower(low));
    if (same(unit(high), upper2)) {
      const bound = point(1, add(origin2, natural(2)));
      return times(collapse2(bound, multiple(bound, coefficient(high))), omegaPower(low));
    }
    if (!level) return scopedProject(upper2, add(high, low));
    level.raised = upper2;
    if (isZero(low)) return high;
    return add(high, scopedProject(upper2, add(high, low)));
  }
  var nextGamma = after(gamma, 4);
  function stepWeight(s, from, to) {
    if (s.level > from.level + 1 || !at2(s, after(from, s.level))) return;
    return s.level === 1 ? to : boundary2(to, s.level - 1);
  }
  function stepSource(x, from, to) {
    if (x.kind !== "point") return;
    const level = same(x, to) ? 1 : x.level + 1;
    if (level > from.level + 1) return;
    const s = after(from, level), weight2 = stepWeight(s, from, to);
    if (weight2 && same(x, weight2)) return s;
  }
  function moveSeries(t, from, to) {
    if (t.kind === "number") return t;
    if (t.kind === "point") {
      if (t.level !== from.level && t.level !== from.level - 1) return;
      if (from.level === to.level) {
        if (t.level !== from.level || t.index.kind !== "number" || compare(t.index, from.index) <= 0) return;
        return point(to.level, add(to.index, difference(from.index, t.index)));
      }
      const index2 = moveSeries(t.index, from, to);
      if (index2) return point(t.level - from.level + to.level, index2);
      return;
    }
    if (t.kind === "sum") {
      const terms3 = t.terms.map((u) => moveSeries(u, from, to));
      if (terms3.every(Boolean)) return join(terms3);
      return;
    }
    if (t.kind === "multiple") {
      const unit2 = moveSeries(t.unit, from, to);
      if (unit2) return multiple(unit2, coefficient(t));
      return;
    }
    if (t.kind === "power") {
      const exponent2 = moveSeries(t.exponent, from, to);
      if (exponent2) return omegaPower(exponent2);
      return;
    }
    if (t.kind !== "projected" && t.kind !== "projection") return;
    const s = t.subscript;
    let target;
    if (t.kind === "projected" && s.level === 1) {
      const anchor3 = anchor(s);
      if (!anchor3) return;
      const host = isOne(s.index.terms[1]) ? anchor(anchor3) : anchor3;
      if (!host || !at2(s, after(host, 1))) return;
      const owner = at2(host, from) ? to : moveSeries(host, from, to);
      if (owner) target = after(owner, 1);
    } else if (t.kind === "projected" && at2(s, from)) target = to;
    else target = moveSeries(s, from, to);
    if (!target) return;
    const body2 = moveSeries(t.argument, from, to);
    if (body2) return t.kind === "projected" ? apply(target, body2) : collapse2(target, body2);
  }
  function higherArgument(parts2, family2 = gamma) {
    const first4 = parts2[0] && unit(parts2[0]);
    if (!first4?.subscript) return;
    const s = first4.subscript, level = family2.level;
    if (s.level > level) {
      if (parts2.length !== 1 || coefficient(parts2[0]) !== 1n || !at2(s, first(level + 1))) return;
      const child2 = unit(first4.argument);
      if (isZero(first4.argument) || point2(child2, s) && isZero(child2.argument))
        return point(level, omegaPower(natural(coefficient(first4.argument) + 1n)));
      const body2 = higherArgument(exposed(first4), s);
      if (body2) return collapse2(s, body2);
      return;
    }
    if (comparePoints(s, family2) < 0) return;
    const lower2 = moveSeries(join(parts2), family2, beta2);
    if (lower2) {
      const inner = terms(lower2), result = betaBase2(inner, void 0, true);
      if (result && result.i === inner.length) {
        const lifted = moveSeries(result.argument, beta2, family2);
        if (lifted) return lifted;
      }
    }
    const next2 = after(family2, level);
    if (point2(first4, family2)) {
      const child2 = first4.argument;
      if (!child2.subscript || !isZero(child2.argument)) return;
      const factor3 = stepWeight(child2.subscript, first(level - 1), family2);
      if (!factor3) return;
      if (child2.subscript.level === 1 ? parts2.length !== 2 || !isOne(parts2[1]) : parts2.length !== 1) return;
      const exponent2 = add(
        multiple(factor3, coefficient(parts2[0])),
        child2.subscript.level === level ? one : zero
      );
      return times(boundary2(family2, level - 1), omegaPower(exponent2));
    }
    const factor2 = stepWeight(s, family2, next2);
    if (!factor2 || parts2.length !== 1 || first4.argument.kind !== "number") return;
    if (s.level === level && isZero(first4.argument))
      return add(factor2, times(collapse2(next2, factor2), omega));
    return multiple(times(factor2, omegaPower(first4.argument)), coefficient(parts2[0]));
  }
  function readSeriesPoint(x) {
    const family2 = first(x.level + 1);
    const lower2 = moveSeries(x, family2, beta2);
    if (!lower2) return;
    const inner = readBeta(lower2, lower2);
    if (inner && point2(inner, beta2)) return moveSeries(inner, beta2, family2);
  }
  function readHigherArgument(a, family2 = gamma) {
    const parts2 = terms(a), first4 = parts2[0];
    if (!first4) return;
    const level = family2.level;
    if (a.kind === "projection" && a.subscript.level === level + 1 && isOne(a.subscript.index)) {
      const inner = readHigherArgument(a.argument, a.subscript);
      if (inner) return apply(a.subscript, inner);
      return;
    }
    if (a.kind === "point" && a.level === level && compare(a.index, omega) >= 0) {
      const child2 = readSeriesPoint(a);
      if (child2) return child2;
    }
    const lower2 = moveSeries(a, family2, beta2);
    if (lower2) {
      const value = collapse2(beta2, lower2), result = readBeta(value, value);
      if (result && point2(result, beta2)) {
        const lifted = moveSeries(result.argument, beta2, family2);
        if (lifted) return lifted;
      }
    }
    const base2 = baseOf(unit(first4)), next2 = after(family2, level);
    if (same(base2, boundary2(family2, level - 1))) {
      if (parts2.length !== 1 || coefficient(first4) !== 1n) return;
      const power3 = terms(difference(base2, log(first4)));
      const s2 = power3[0] && stepSource(unit(power3[0]), first(level - 1), family2);
      if (!s2 || (s2.level === level ? power3.length !== 2 || !isOne(power3[1]) : power3.length !== 1)) return;
      const more = multiple(apply(family2, apply(s2)), coefficient(power3[0]));
      return s2.level === 1 ? sum([more, one]) : more;
    }
    const s = stepSource(base2, family2, next2);
    if (!s) return;
    if (parts2.length === 2 && s.level === level && same(a, add(base2, times(collapse2(next2, base2), omega))))
      return apply(s);
    const shift = difference(base2, log(first4));
    if (parts2.length === 1 && shift.kind === "number") return multiple(apply(s, shift), coefficient(first4));
  }
  function limitSeries(x, closed2 = false) {
    const parts2 = exposed(x), first4 = parts2[0] && unit(parts2[0]);
    const repeat = first4 && point2(first4, gamma) && isZero(first4.argument);
    const index2 = repeat ? omegaPower(natural(coefficient(parts2[0]) + 1n)) : omega;
    const base2 = point(3, index2), rest2 = repeat ? parts2.slice(1) : parts2;
    if (!rest2.length) return base2;
    if (!repeat) {
      const argument = higherArgument(parts2);
      if (argument) return collapse2(gamma, argument);
    }
    if (rest2.length !== 1) return;
    const child2 = unit(rest2[0]), n = coefficient(rest2[0]);
    if (point2(child2, after(beta2, 1)) && isZero(child2.argument))
      return times(power(base2, natural(n)), closed2 ? base2 : secondBeta);
    if (n !== 1n) return;
    if (point2(child2, after(beta2, 2)) && isZero(child2.argument)) return boundary2(base2, 1);
    if (point2(child2, secondBeta)) {
      if (isZero(child2.argument)) return boundary2(base2, 2);
      const next2 = unit(child2.argument);
      if (point2(next2, gamma)) {
        const value = limitSeries(next2);
        if (value?.level === 3) return point(3, add(index2, multiple(value.index, coefficient(child2.argument))));
      }
    }
  }
  function seriesExponent(parts2, origin2, scope2, final, link, inPower = false) {
    const out = [];
    const inner = scope2?.slot;
    const marker = inner ? scope2.slot : self;
    for (let i = 0; i < parts2.length; i++) {
      const term = parts2[i], x = unit(term), n = coefficient(term);
      const end = i + 1 === parts2.length;
      let value;
      if (point2(x, marker)) {
        if (isZero(x.argument)) {
          if (n > 1n) out.push(multiple(origin2, n - 1n));
          if (!end) value = origin2;
          else if (link) {
            link.used = true;
            value = link.value;
          } else value = inner ? scope2.upper ?? third : second2;
          out.push(value);
          continue;
        }
        if (point2(unit(x.argument), after(marker, 1)) && isZero(unit(x.argument).argument)) {
          const bound = boundary2(origin2, 1);
          const count = coefficient(x.argument);
          value = origin2 === beta2 ? inPower ? collapse2(seriesLow, multiple(seriesLow, count)) : multiple(beta2, count) : (inPower || i > 0 || count > 1n) && movable(origin2) ? collapse2(bound, multiple(bound, count)) : bound;
        } else {
          const e = seriesExponent(exposed(x), origin2, scope2, final && end, end ? link : void 0);
          if (e) value = times(origin2, omegaPower(e));
        }
      } else if (origin2 === beta2 && point2(x, gamma)) {
        const closed2 = n === 1n && point2(unit(x.argument), after(beta2, 1)) && isZero(unit(x.argument).argument) && i + 1 < parts2.length && point2(parts2[i + 1], gamma) && isZero(parts2[i + 1].argument);
        value = limitSeries(x, closed2);
        if (closed2) i++;
      } else if (origin2 === beta2 && comparePoints(name(x), beta2) >= 0) {
        const base2 = point2(x, beta2) ? seriesEdge : seriesWeight(x.subscript);
        if (!base2) return;
        const e = seriesExponent(exposed(x), origin2, scope2, final && end, end ? link : { value: beta2 }, true);
        if (e) value = startsHigherBeta(x) ? scopedProject(secondBeta, e) : times(base2, omegaPower(e));
      } else if (origin2 === beta2 && point2(x, second2) && point2(x.argument, nested.slot) && isZero(x.argument.argument)) {
        value = inPower ? collapse2(seriesSelf, seriesSelf) : add(seriesLow, beta2);
      } else if (!scope2 && point2(x, second2) && movable(origin2)) {
        value = indexFactor(x, origin2, final && end, end ? link : void 0) ?? raisedFactor(x, origin2);
      } else if (inner && scope2.anchor && aboveSecond(x)) {
        value = indexFactor(x, scope2.anchor, final && end, end ? link : void 0);
      } else if (inner && scope2.anchor && point2(x, after(scope2.owner, 2))) {
        if (!isZero(x.argument) && comparePoints(name(unit(exposed(x)[0])), x.subscript) <= 0) {
          const power3 = seriesExponent(exposed(x), origin2, scope2, final && end, end ? link : void 0, true);
          if (power3) value = times(boundary2(origin2, 1), omegaPower(power3));
        } else value = nestedIndex(x, origin2);
      } else if (inner && point2(x, third) && isZero(x.argument)) {
        value = boundary2(origin2, 1);
      } else if (inner && scope2.anchor && point2(x, self) && point2(x.argument, nextSelf2) && isZero(x.argument.argument)) {
        const bound = boundary2(scope2.anchor, 1);
        value = collapse2(bound, bound);
      } else if (inner && (scope2.anchor || scope2.head) && point2(x, self) && end && link && isZero(x.argument)) {
        value = link.value;
        link.used = true;
      } else value = factorValue(x, inner ? scope2.anchor ?? second2 : origin2, scope2, final && end);
      if (!value) return;
      if (final && end && n > 1n && point2(x, scope2?.next ?? lower) && isZero(x.argument))
        out.push(multiple(alpha, n - 1n), value);
      else out.push(multiple(value, n));
    }
    return add(...out);
  }
  var seriesOwner = (scope2) => scope2?.head ? after(scope2.owner, 2) : second2;
  function seriesLayer(head, scope2) {
    const owner = seriesOwner(scope2);
    return { owner, slot: after(owner, 1), upper: scopedProject(beta2, add(head, seriesEdge)), head };
  }
  function startsSeries(x, scope2) {
    return point2(x, seriesOwner(scope2)) && !isZero(x.argument) && point2(unit(exposed(x)[0]), beta2);
  }
  function seriesDigits(parts2, scope2, final, link, upper2) {
    const digits2 = [];
    let i = 0, closes = false, consumed = false, extension;
    while (i < parts2.length && point2(unit(parts2[i]), beta2)) {
      const child2 = unit(parts2[i]), end = i + 1 === parts2.length;
      const body2 = exposed(child2);
      if (end && coefficient(parts2[i]) === 1n && body2.length && startsSeries(body2.at(-1), scope2)) {
        const value2 = seriesExponent([...body2.slice(0, -1), apply(beta2)], beta2, scope2, false);
        if (!value2) return;
        digits2.push(omegaPower(value2));
        extension = body2.at(-1);
        closes = false;
        i++;
        break;
      }
      const slot = end ? link : { value: beta2 };
      const value = seriesExponent(body2, beta2, scope2, final && end, slot, true);
      if (!value) return;
      const n = coefficient(parts2[i]);
      const digit3 = upper2 && startsHigherBeta(child2) ? (x) => scopedProject(secondBeta, x) : omegaPower;
      if (end && n > 1n && point2(leafOf(child2), scope2?.slot ?? self)) {
        const earlier2 = seriesExponent(body2, beta2, scope2, false, { value: beta2 }, true);
        if (!earlier2) return;
        digits2.push(multiple(digit3(earlier2), n - 1n), digit3(value));
      } else digits2.push(multiple(digit3(value), n));
      if (insideBeta(child2)) closes = point2(leafOf(child2), beta2);
      i++;
      if (slot?.used && !end && parts2[i].kind === "number") {
        if (isOne(parts2[i])) i++;
        else consumed = true;
      }
    }
    if (closes) digits2.push(one);
    return { power: add(...digits2), i, consumed, extension };
  }
  function openSeries(parts2) {
    const path = spine(join(parts2));
    for (let i = 0; i + 1 < path.length; i++) {
      const { point: s, before } = path[i];
      if (s.level !== 2 || !at2(s, second2) && !seriesWeight(s)) continue;
      const next2 = after(s, 3), child2 = path[i + 1];
      const closed2 = i + 2 === path.length && isZero(child2.before) && at2(child2.point, after(s, 1));
      if (closed2 && at2(s, second2)) return;
      if (!closed2 && !at2(child2.point, next2)) return;
      const body2 = sum([before, apply(next2)]);
      const head = terms(enclose(path, body2, 0, i - 1));
      if (closed2) return { head };
      const argument = enclose(path, zero, i + 1);
      const inner = at2(s, second2) ? argument : rebind(argument, { point: s, image: second2 });
      return { head, branch: apply(second2, inner) };
    }
  }
  function restoreSeries(high, child2) {
    const path = spine(high), last2 = path.at(-1);
    const q = last2.point;
    if (q.level !== 3 || q.index.kind !== "number") return;
    const s = isOne(q.index) ? second2 : after(point(3, predecessor(q.index)), 2);
    const body2 = !child2 ? apply(after(s, 1)) : at2(s, second2) ? child2 : rebind(child2, { point: second2, image: s });
    return enclose(path, sum([last2.before, apply(s, body2)]), 0, path.length - 2);
  }
  function finiteSeries(parts2, owner, final) {
    const upper2 = after(owner, owner.level);
    const first4 = unit(parts2[0]);
    if (point2(first4, upper2)) {
      const out = [], bound = after(upper2, upper2.level);
      for (const part of parts2) {
        const child2 = unit(part);
        if (!point2(child2, upper2) || isZero(child2.argument)) return;
        const inner = finiteSeries(exposed(child2), upper2, final);
        if (!inner) return;
        let n = coefficient(part);
        if (!out.length) {
          out.push(inner);
          n--;
        }
        if (n) out.push(multiple(collapse2(bound, inner), n));
      }
      return add(...out);
    }
    if (owner === beta2 || !point2(first4, after(owner, 1))) return;
    const local = moveSeries(join(parts2), owner, beta2);
    if (!local) return;
    const body2 = terms(local), value = seriesStart(body2, void 0, final);
    if (value && value.i === body2.length && !value.consumed) return moveSeries(value.argument, beta2, owner);
  }
  function seriesStart(parts2, scope2, final, link) {
    let k = 0;
    while (k < parts2.length && comparePoints(name(unit(parts2[k])), beta2) > 0) k++;
    const digits2 = seriesDigits(parts2.slice(k), scope2, final, link, k > 0);
    if (!digits2) return;
    let argument, opened;
    if (!k) {
      argument = times(seriesEdge, omegaPower(add(one, digits2.power)));
    } else {
      if (!scope2 && k === parts2.length) opened = openSeries(parts2);
      const { upper: upper2, owner, copies } = seriesHead(opened?.head ?? parts2.slice(0, k));
      if (!scope2 && !opened && k === parts2.length && point2(unit(parts2[0]), secondBeta)) {
        const raised = finiteSeries(parts2, beta2, final);
        if (raised) return { base: scopedProject(beta2, raised), argument: raised, i: k };
      }
      const slot = k < parts2.length ? { value: beta2 } : void 0;
      let head = seriesExponent(upper2, beta2, scope2, final && k === parts2.length, slot);
      if (slot?.used && parts2[k].kind === "number") digits2.consumed = true;
      if (!head) return;
      if (copies > 1n) head = add(head, multiple(collapse2(after(owner, 3), head), copies - 1n));
      const closes = !opened && name(leafOf(unit(upper2.at(-1)))).level === beta2.level;
      const power3 = add(closes ? one : zero, digits2.power);
      argument = isZero(power3) ? head : add(head, scopedProject(secondBeta, add(head, power3)));
    }
    let i = k + digits2.i, branch = opened?.branch ?? digits2.extension;
    let count = 1n;
    if (compare(argument, seriesFixed) >= 0 && i < parts2.length && startsSeries(unit(parts2[i]), scope2)) {
      branch = parts2[i++];
    }
    if (branch) {
      const group2 = exposed(unit(branch)), inner = seriesLayer(argument, scope2);
      const children2 = exposed(unit(group2[0]));
      let slot = link;
      if (group2.length > 1) {
        if (group2.length !== 2 || !point2(group2[1], beta2) || !point2(leafOf(unit(group2[0])), inner.slot)) return;
        const following = exposed(group2[1]), after2 = betaBase2(following, inner, final, link);
        if (!after2 || after2.i !== following.length) return;
        slot = { value: scopedProject(beta2, add(argument, after2.argument)) };
      }
      const continuation = betaBase2(children2, inner, final && i === parts2.length, slot);
      if (group2.length > 1 && !slot.used) return;
      if (!continuation || continuation.i !== children2.length) return;
      let tail2 = continuation.argument;
      if (k && startsHigherBeta(unit(group2[0]))) {
        const terms3 = terms(tail2);
        let j = terms3.length;
        while (j && compare(terms3[j - 1], secondBeta) < 0) j--;
        tail2 = add(collapse2(secondBeta, join(terms3.slice(0, j))), join(terms3.slice(j)));
      }
      argument = add(argument, multiple(tail2, coefficient(branch)));
      count = coefficient(group2[0]);
    }
    return { base: multiple(scopedProject(beta2, argument), count), argument, i, consumed: digits2.consumed };
  }
  function betaBase2(parts2, scope2, final, link) {
    const first4 = seriesStart(parts2, scope2, final, link);
    if (!first4) return;
    let { base: base2, argument, i } = first4;
    if (scope2 !== nested && (principal2(base2, beta2) || base2.kind === "indexed" || scope2?.head)) {
      const start = i;
      while (i < parts2.length) {
        const part = unit(parts2[i]);
        const marker = scope2?.head ? scope2.slot : self;
        if (!point2(part, second2) && !(point2(part, marker) && point2(unit(part.argument), after(marker, 1)))) break;
        i++;
      }
      if (start < i) {
        const tail2 = seriesExponent(parts2.slice(start, i), beta2, scope2, final && i === parts2.length);
        if (!tail2) return;
        argument = add(argument, tail2);
        base2 = scopedProject(beta2, argument);
      }
    }
    if (scope2?.anchor && movable(base2)) base2 = offsetPoint(scope2.anchor, base2);
    return { base: base2, argument, i, consumed: first4.consumed };
  }
  function betaValue(x, scope2, final, link, previous) {
    const parts2 = exposed(x), first4 = betaBase2(parts2, scope2, final, link);
    if (!first4) return;
    const { base: base2, i } = first4;
    const term = parts2[i];
    if (scope2?.anchor && movable(base2) && i + 1 === parts2.length) {
      const high = innerIndex(term, after(scope2.owner, 2), base2, previous, final, link);
      if (high) return high;
    }
    if (!scope2 && movable(base2) && term && aboveSecond(unit(term))) {
      const last2 = i + 1 === parts2.length, n = coefficient(term);
      const upper2 = nextIndex(base2);
      const level = { inside: previous?.length && compare(firstIndex(previous[0]), upper2) > 0 };
      const high = indexFactor(unit(term), base2, final && last2, last2 ? link : void 0, level);
      if (high) {
        const low = seriesExponent(parts2.slice(i + 1), base2, scope2, final, link);
        if (!low) return;
        if (!level.raised && !level.inside) return times(base2, omegaPower(add(multiple(high, n), low)));
        if (!level.inside && last2 && n === 1n) return high;
        const copies = multiple(collapse2(upper2, high), n - 1n);
        const value = add(high, copies, low);
        if (!level.inside) return add(high, scopedProject(upper2, value));
        return returnAt(previous, value, upper2);
      }
    }
    if (!scope2 && movable(base2) && term && point2(term, self) && !isZero(term.argument) && point2(unit(exposed(term)[0]), nextSelf2)) {
      const bound = boundary2(base2, 1);
      const high = factorExponent(exposed(term), base2, { marker: nextSelf2 }, true, nextSelf2);
      if (high) {
        const low = seriesExponent(parts2.slice(i + 1), base2, scope2, final, link);
        if (low) return same(high, bound) && isZero(low) ? bound : collapse2(bound, add(high, low));
      }
    }
    const power3 = seriesExponent(parts2.slice(i), base2, scope2, final, link);
    if (power3) return times(base2, omegaPower(first4.consumed ? predecessor(power3) : power3));
  }
  function headValue(x, scope2, final = true, link, previous) {
    if (aboveSecond(x)) {
      let t = x;
      while (t.argument.kind === "projected" && point2(t.argument, after(t.subscript, 2)) && !isZero(t.argument.argument) && comparePoints(name(unit(exposed(t.argument)[0])), t.argument.subscript) > 0) t = t.argument;
      const parts2 = exposed(t);
      if (parts2.length > 1 && name(unit(parts2[0])).level === 1) {
        const start = factorValue(unit(parts2[0]), second2, scope2, false);
        const exp = factorExponent(parts2.slice(1), second2, scope2, final);
        if (start && exp) return times(multiple(start, coefficient(parts2[0])), omegaPower(exp));
        return;
      }
      let k = 0;
      while (k < parts2.length && comparePoints(name(unit(parts2[k])), second2) > 0) k++;
      if (k && k < parts2.length && point2(unit(parts2[0]), third)) {
        const head = factorExponent(parts2.slice(0, k), second2, scope2, false);
        const low = factorExponent(parts2.slice(k), second2, scope2, final);
        if (head && low) return add(head, collapse2(third, add(head, low)));
      }
      return factorExponent(parts2, second2, scope2, final);
    }
    if (!point2(x, beta2)) return factorValue(x, second2, scope2, final);
    return betaValue(x, scope2, final, link, previous);
  }
  function readFactors(x, origin2, scope2) {
    const parts2 = [];
    for (const t of terms(x)) {
      const y = readFactor(unit(t), origin2, scope2);
      if (!y) return;
      parts2.push(multiple(y, coefficient(t)));
    }
    return sum(parts2);
  }
  function indexSource(b, origin2, point3 = second2) {
    if (b.kind !== "point") return;
    const host = b.level === 2 ? b : anchor(b);
    if (!movable(host ?? zero) || compare(host, origin2) <= 0) return;
    const n = difference(origin2.index, host.index);
    if (n.kind !== "number") return;
    const owner = point(2, add(predecessor(point3.index), n));
    const s = after(owner, b.level === 1 ? 2 : 1);
    const weight2 = indexWeight(s, origin2, point3);
    if (weight2 && same(weight2, b)) return s;
  }
  function readRaisedBeta(x, origin2, link, pending, host = second2) {
    if (x.kind === "projection" && same(x.argument, x.subscript) && x.subscript.level === 1) {
      const bound = origin(x.subscript);
      if (!movable(bound)) return;
      const start = readRaisedBeta(bound, origin2, link, pending, host), slot = after(host, 1);
      if (start) return apply(beta2, sum([start.argument, apply(slot, apply(after(slot, 1)))]));
      return;
    }
    const lead = baseOf(x), edge3 = lead.kind === "point" && lead.level === 1;
    const base2 = edge3 ? anchor(lead) : lead;
    if (!base2 || !movable(base2) || compare(base2, origin2) <= 0 || edge3 && !same(lead, boundary2(base2, 1))) return;
    const delta = difference(origin2.index, base2.index);
    if (compare(delta, omega) < 0) return;
    const parts2 = terms(delta).slice();
    const local = {};
    const power3 = log(x), rest2 = difference(lead, power3);
    const extra = readSeriesExponent(rest2, base2, atIndex(origin2, host), local);
    if (!extra) return;
    const startDepth = BigInt(host.index.value);
    let depth = parts2.reduce((n, t) => n + coefficient(t), startDepth - 1n);
    if (depth > 0xffffffffn) throw new RangeError("展开 α 下标所需的作用域数超过 JS 数组长度");
    const owner = (n) => point(2, natural(n));
    let branch = edge3 && !same(rest2, power3) ? apply(owner(depth + 1n)) : zero;
    if (isSuccessor(delta)) {
      if (!edge3) branch = apply(after(owner(depth), 1));
      for (let n = coefficient(parts2.pop()); n > 0n; n--) branch = apply(owner(depth--), branch);
    }
    let entry;
    for (let i = parts2.length - 1; i >= 0; i--) {
      const start = point(2, unit(parts2[i])), prefix = readBeta(start, start, atIndex(origin2, host), local);
      if (!prefix) return;
      for (let n = coefficient(parts2[i]); n > 0n; n--) {
        entry = apply(beta2, sum([prefix.argument, branch, depth === startDepth ? extra : zero]));
        if (depth > startDepth) branch = apply(owner(depth--), entry);
      }
    }
    if (!local.target) return entry;
    if (same(local.target, origin2)) {
      if (link) link.target = origin2;
      return entry;
    }
    const next2 = readRaisedBeta(local.target, origin2, void 0, void 0, host);
    if (next2 && pending) {
      pending.follow = next2;
      return entry;
    }
    if (next2) return sum([entry, next2]);
  }
  function beforeIndex(x) {
    if (!movable(x)) return;
    const parts2 = terms(x.index), last2 = parts2.at(-1);
    return point(2, join([...parts2.slice(0, -1), ...terms(multiple(unit(last2), coefficient(last2) - 1n))]));
  }
  function readInnerIndex(value, origin2, host, link) {
    const terms3 = terms(value);
    if (terms3.length < 2) return;
    const first4 = firstIndex(unit(terms3[0]));
    if (!movable(first4) || compare(first4, nextIndex(origin2)) <= 0) return;
    const term = unit(terms3.at(-1)), base2 = baseOf(term);
    const projected = base2.kind === "projection" && movable(base2.subscript) && isSuccessor(base2.subscript.index);
    let prior = beforeIndex(projected ? base2.subscript : base2), cut2;
    if (!projected && term.kind === "power" && movable(base2) && compare(base2, first4) < 0) {
      const shift = terms(difference(base2, log(term)));
      const anchor3 = beforeIndex(shift.at(-1) ?? zero);
      if (anchor3 && compare(anchor3, origin2) > 0 && compare(anchor3, base2) < 0) {
        prior = anchor3;
        cut2 = times(base2, omegaPower(add(...shift.slice(0, -1), anchor3)));
      }
    }
    if (!prior || compare(prior, origin2) <= 0 || compare(prior, first4) >= 0) return;
    const previous = join(cut2 ? [...terms3.slice(0, -1), cut2] : terms3.slice(0, -1));
    const argument = projected ? add(base2.argument, difference(base2, log(term))) : value;
    const next2 = after(host, 2);
    const opening = same(prior, nextIndex(origin2)) ? void 0 : readRaisedBeta(prior, origin2, void 0, void 0, host);
    if (!opening && !same(prior, nextIndex(origin2))) return;
    const prefix = readIndexSum(previous, origin2, void 0, host);
    const body2 = readIndexSum(argument, prior, link, next2);
    if (!prefix || !body2) return;
    const branch = apply(next2, body2);
    return sum([prefix, opening ? apply(beta2, sum([opening.argument, branch])) : branch]);
  }
  function readIndexSum(value, origin2, link, host = second2) {
    const inner = readInnerIndex(value, origin2, host, link);
    if (inner) return inner;
    const parts2 = terms(value), out = [];
    let follow;
    for (let i = 0; i < parts2.length; i++) {
      const t = parts2[i], x = unit(t), b = baseOf(x), s = indexSource(b, origin2, host);
      if (!s && compare(b, nextIndex(origin2)) >= 0) {
        const pending = {};
        const entry = readRaisedBeta(x, origin2, i + 1 === parts2.length ? link : void 0, pending, host);
        if (!entry) return;
        if (follow && compare2(entry, follow) <= 0) out.push(follow);
        follow = pending.follow;
        out.push(multiple(entry, coefficient(t)));
        continue;
      }
      if (follow) {
        out.push(follow);
        follow = void 0;
      }
      if (!s) {
        const rest2 = readSeriesExponent(join(parts2.slice(i)), origin2, void 0, link);
        if (!rest2) return;
        out.push(rest2);
        break;
      }
      const power3 = difference(b, log(x));
      const body2 = readIndexSum(power3, origin2, i + 1 === parts2.length ? link : void 0, host);
      if (!body2) return;
      out.push(multiple(apply(s, body2), coefficient(t)));
    }
    if (follow) out.push(follow);
    return sum(out);
  }
  function readIndexFactor(x, origin2, link) {
    const base2 = baseOf(x);
    if (base2.kind !== "point" || base2.level !== 1 || compare(base2.index, origin2) <= 0 || compare(base2.index, nextIndex(origin2)) >= 0) return;
    const exponent2 = difference(base2, log(x));
    const parts2 = terms(difference(successor(origin2), base2.index)), out = [];
    for (const part of parts2) {
      const digits2 = readSeriesExponent(log(unit(part)), origin2, void 0, isZero(exponent2) ? link : void 0);
      if (!digits2) return;
      out.push(multiple(apply(third, digits2), coefficient(part)));
    }
    const rest2 = readSeriesExponent(exponent2, origin2, void 0, link);
    if (rest2) return apply(second2, sum([...out, rest2]));
  }
  function firstIndex(x) {
    let base2 = baseOf(x);
    while (base2.kind === "point" && base2.level === 1) base2 = unit(terms(base2.index)[0]);
    if (base2.kind === "point" && base2.level === 2 && (base2.index.kind === "sum" || base2.index.kind === "multiple")) base2 = point(2, unit(terms(base2.index)[0]));
    return base2;
  }
  function readSeriesExponent(t, origin2, scope2, link, inside = false, owner = beta2) {
    const parts2 = terms(t), out = [];
    const local = scope2?.slot;
    const marker = local ? scope2.slot : self;
    for (let i = 0; i < parts2.length; i++) {
      const part = parts2[i], x = unit(part), b = baseOf(x), n = coefficient(part);
      const end = i + 1 === parts2.length;
      let u;
      const high = origin2 === beta2 && seriesSource(b);
      if (inside && same(x, beta2)) {
        const preceding = out.at(-1);
        if (preceding && point2(preceding, second2) && isZero(preceding.argument) && n === 1n)
          out[out.length - 1] = apply(second2, apply(nested.slot));
        else out.push(apply(marker, multiple(apply(after(marker, 1)), n)));
        continue;
      }
      if (origin2 === beta2 && principal2(x, gamma)) {
        const body2 = readHigherArgument(x.argument);
        if (!body2) return;
        u = apply(gamma, body2);
      } else if (origin2 === beta2 && !high && x.kind === "point" && x.level === beta2.level && compare(x, betaLimit) > 0) {
        u = readSeriesPoint(x);
        if (!u) return;
      } else if (origin2 === beta2 && principal2(b, secondBeta) && compare(b.argument, secondBeta) >= 0) {
        const value = add(b.argument, difference(b, log(x)));
        const child2 = readSeriesExponent(value, beta2, scope2, end ? link : void 0);
        if (!child2) return;
        u = apply(beta2, child2);
      } else if (high) {
        if (high.s === gamma && same(b, betaLimit) && x.kind === "power" && n === 1n) {
          const factors = terms(log(x)), closed2 = factors.length === 1;
          if (same(unit(factors[0]), b) && (closed2 || factors.length === 2 && same(factors[1], secondBeta))) {
            const count = coefficient(factors[0]) - BigInt(closed2);
            out.push(apply(gamma, multiple(apply(after(beta2, 1)), count)));
            if (closed2) out.push(apply(gamma));
            continue;
          }
        }
        const shift = difference(b, log(x));
        const extra = readSeriesExponent(shift, origin2, scope2, end ? link : void 0, false, high.owner);
        if (!extra) return;
        u = multiple(apply(high.s, high.prefix ? sum([high.prefix, extra]) : extra), n);
        for (let j = BigInt(high.owner.index.value); j > BigInt(owner.index.value); j--) u = apply(point(3, natural(j)), u);
        out.push(u);
        continue;
      } else if (origin2 === beta2 && i === 1 && out.length === 1 && x.kind === "projection" && x.subscript.kind === "point" && x.subscript.level === 3 && x.subscript.index.kind === "number" && compare(x.subscript, secondBeta) > 0 && same(x.argument, parts2[0])) {
        const previous = out.at(-1);
        if (!point2(previous, point(3, predecessor(x.subscript.index)))) return;
        out[out.length - 1] = multiple(previous, n + 1n);
        continue;
      } else if (same(b, origin2) || origin2 === beta2 && same(b, seriesEdge)) {
        const s = same(b, origin2) ? marker : beta2;
        const shift = difference(b, log(x));
        const extra = readSeriesExponent(shift, origin2, scope2, end ? link : void 0);
        if (!extra) return;
        if (end && isZero(extra) && s === marker && link) link.target = origin2;
        u = apply(s, extra);
      } else if (local && scope2.upper && same(x, scope2.upper)) {
        u = apply(marker);
      } else if (local && scope2.head && end && link && principal2(x, beta2) && compare(x.argument, scope2.head) > 0) {
        link.continuation = difference(scope2.head, x.argument);
        u = apply(marker);
      } else if (end && link && compare(x, initial2) >= 0 && compare(x, origin2) < 0 && (x.kind === "point" && x.level === 2 || principal2(x, beta2) || x.kind === "indexed") && n === 1n) {
        link.target = x;
        u = apply(local && (scope2.head || scope2.anchor && same(x, scope2.anchor)) ? self : marker);
      } else if (local && scope2.anchor && principal2(x, scope2.upper)) {
        u = readIndexedBranch(x.argument, scope2.anchor, end ? link : void 0);
      } else if (!scope2 && movable(origin2) && principal2(x, nextIndex(origin2))) {
        u = readIndexedBranch(x.argument, origin2, end ? link : void 0);
      } else if (!scope2 && movable(origin2) && principal2(x, boundary2(origin2, 1)) && same(unit(x.argument), x.subscript)) {
        u = apply(self, multiple(apply(nextSelf2), coefficient(x.argument)));
      } else if (!scope2 && movable(origin2) && b.kind === "point" && b.level === 1 && compare(b, origin2) > 0) {
        u = readIndexFactor(x, origin2, end ? link : void 0);
      } else if (local && scope2.anchor && principal2(x, boundary2(scope2.anchor, 1)) && same(x.subscript, x.argument)) {
        u = apply(self, apply(nextSelf2));
      } else if (local && same(b, boundary2(origin2, 1))) {
        const exponent2 = readSeriesExponent(difference(b, log(x)), origin2, scope2, end ? link : void 0);
        if (!exponent2) return;
        u = apply(scope2.owner ? after(scope2.owner, 2) : third, exponent2);
      } else if (origin2 === beta2 && principal2(x, seriesSelf) && same(x.argument, seriesSelf)) {
        u = apply(second2, apply(nested.slot));
      } else if (origin2 === beta2 && principal2(x, seriesLow) && same(unit(x.argument), seriesLow)) {
        u = apply(marker, multiple(apply(after(marker, 1)), coefficient(x.argument)));
      } else u = readFactor(x, local ? scope2.anchor ?? second2 : origin2, scope2);
      if (!u) return;
      out.push(multiple(u, n));
    }
    return sum(out);
  }
  function seriesArgument(b) {
    if (principal2(b, beta2)) return b.argument;
    if (b.kind === "indexed" && b.name === "αfp") return times(times(seriesEdge, beta2), b.index);
    if (b.kind !== "point" || b.level !== 2 || compare(b, initial2) < 0) return;
    if (!same(omegaPower(log(b.index)), b.index)) return;
    return times(seriesEdge, b.index);
  }
  function readIndexedBranch(x, origin2, link) {
    const lead = baseOf(unit(terms(x)[0])), s = indexSource(lead, origin2);
    if (!s && compare(lead, nextIndex(origin2)) < 0) return;
    let part = readIndexSum(x, origin2, link);
    if (!part) return;
    const owner = s ? anchor(s) ?? point(2, predecessor(s.index)) : second2;
    for (let n = BigInt(owner.index.value); n > 1n; n--) part = apply(point(2, natural(n)), part);
    return part;
  }
  function readFiniteSeries(argument, start = 1n) {
    const parts2 = terms(argument);
    const bound = baseOf(unit(parts2[0] ?? zero));
    if (bound.kind !== "point" || bound.level !== beta2.level || bound.index.kind !== "number") return;
    let level = BigInt(bound.index.value) - 1n;
    if (level <= start) return;
    const owner = point(beta2.level, natural(level));
    let i = 1;
    while (i < parts2.length && compare(parts2[i], bound) >= 0) i++;
    if (i < parts2.length && unit(parts2[i]).kind !== "projection") i = parts2.length;
    const local = moveSeries(join(parts2.slice(0, i)), owner, beta2);
    if (!local) return;
    const value = collapse2(beta2, local), inner = readBetaAtStart(value, value);
    if (!inner || !point2(inner, beta2)) return;
    const body2 = moveSeries(inner.argument, beta2, owner);
    if (!body2 || !point2(unit(terms(body2)[0] ?? zero), after(owner, 1))) return;
    let layer = terms(body2).slice();
    const descend = (outer) => {
      while (level > outer) layer = [apply(point(beta2.level, natural(level--)), join(layer))];
    };
    for (; i < parts2.length; i++) {
      const term = unit(parts2[i]), s = term.subscript;
      if (term.kind !== "projection" || s.level !== beta2.level || s.index.kind !== "number") return;
      const outer = BigInt(s.index.value) - 2n;
      if (outer < start || outer > level) return;
      descend(outer);
      const extra = readFiniteSeries(term.argument, outer);
      if (!extra) return;
      append2(layer, multiple(extra, coefficient(parts2[i])));
    }
    descend(start);
    return join(layer);
  }
  function readBeta(x, base2, scope2, link) {
    if (!scope2 && principal2(base2, beta2) && same(x, base2)) {
      const shifted2 = readFiniteSeries(base2.argument);
      if (shifted2) return apply(beta2, shifted2);
    }
    return readBetaAtStart(x, base2, scope2, link);
  }
  function readBetaAtStart(x, base2, scope2, link) {
    const argument = seriesArgument(base2);
    if (!argument) return;
    const terms3 = terms(argument), main = terms3[0] && unit(terms3[0]);
    if (!main) return;
    const out = [];
    let power3 = zero, k = 0, finish = false, upperTail, reopen2 = false;
    const upper2 = compare(main, secondBeta) >= 0;
    if (upper2) {
      while (k < terms3.length && compare(terms3[k], secondBeta) >= 0) k++;
      const head = join(terms3.slice(0, k));
      const slot = {};
      const high = readSeriesExponent(head, beta2, scope2, slot);
      finish = slot.target === beta2 && k === terms3.length;
      if (!high) return;
      out.push(high);
      const closes2 = name(leafOf(last(high))).level === beta2.level;
      const term = terms3[k], returned = term && baseOf(unit(term));
      if (returned && principal2(returned, secondBeta) && compare(returned.argument, head) <= 0 && same(returned, unit(term))) {
        upperTail = returned.argument;
      } else if (returned && principal2(returned, secondBeta) && compare(returned.argument, head) >= 0) {
        if (coefficient(term) !== 1n) return;
        power3 = add(difference(head, returned.argument), difference(returned, log(term)));
        k++;
      }
      if (closes2) {
        if (isZero(power3)) reopen2 = true;
        else power3 = difference(one, power3);
      }
    } else {
      if (!same(baseOf(main), seriesEdge)) return;
      power3 = difference(one, difference(seriesEdge, log(main)));
      k++;
    }
    const digits2 = terms(power3);
    let closes = false, follower;
    for (let i = 0; i < digits2.length; i++) {
      const t = digits2[i], current = {};
      if (closes && t.kind === "number") {
        out.push(multiple(apply(beta2), coefficient(t) - 1n));
        closes = false;
        continue;
      }
      const value = unit(t), inner = baseOf(value);
      const exponent2 = upper2 && principal2(inner, secondBeta) ? add(inner.argument, difference(inner, log(value))) : log(value);
      const body2 = readSeriesExponent(exponent2, beta2, scope2, current);
      if (!body2) return;
      const digit3 = apply(beta2, body2);
      if (!isZero(body2)) closes = point2(leafOf(digit3), beta2);
      out.push(multiple(digit3, coefficient(t)));
      if (current.continuation && i + 1 === digits2.length) {
        const next2 = collapse2(beta2, current.continuation);
        follower = readBeta(next2, next2, scope2);
        if (!follower) return;
      }
      if (current.target && i + 1 === digits2.length) {
        if (current.target === beta2) finish = true;
        else if (link) link.target = current.target;
        else return;
      }
    }
    const repeated2 = upper2 ? 0n : coefficient(terms3[0]) - 1n;
    const nextSeries = terms3[k] && same(baseOf(unit(terms3[k])), seriesEdge);
    if (compare(main, seriesFixed) >= 0 && (upperTail || repeated2 || nextSeries)) {
      const rest2 = terms3.slice(k);
      if (upperTail) rest2[0] = upperTail;
      if (repeated2) rest2.unshift(main);
      const layer = seriesLayer(main, scope2), next2 = collapse2(beta2, join(rest2));
      const child2 = readBeta(next2, next2, layer, link);
      if (!child2 || repeated2 > 1n && terms3.length > k) return;
      const branch = multiple(apply(layer.owner, child2), repeated2 || 1n);
      if (reopen2) {
        const opened = restoreSeries(out.pop(), child2);
        if (!opened) return;
        out.push(opened);
      } else if (closes) {
        const digit3 = out.pop();
        if (!digit3 || !point2(unit(digit3), beta2)) return;
        const path = spine(unit(digit3)), tip = path.at(-1);
        if (path.length < 2 || !at2(tip.point, beta2)) return;
        const body2 = enclose(path, sum([tip.before, branch]), 0, path.length - 2);
        out.push(multiple(unit(digit3), coefficient(digit3) - 1n), body2);
      } else out.push(branch);
      finish = false;
    } else if (reopen2) {
      if (terms3.length !== k) return;
      const opened = restoreSeries(out.pop());
      if (!opened) return;
      out.push(opened);
    } else if (terms3.length > k) {
      const inner = readSeriesExponent(join(terms3.slice(k)), beta2, scope2, void 0, true);
      if (!inner) return;
      out.push(inner);
      finish = false;
    }
    if (!scope2 && movable(base2)) {
      const part = readIndexedBranch(x, base2, link);
      if (part) return apply(beta2, sum([...out, part]));
    }
    const extra = readSeriesExponent(difference(base2, log(x)), base2, scope2, link);
    if (!extra) return;
    if (finish && extra.kind === "number") out.push(one);
    const entry = apply(beta2, sum([...out, extra]));
    return follower ? sum([entry, follower]) : entry;
  }
  function readHead(x, scope2, link) {
    const base2 = baseOf(x);
    if (x.kind === "projection" && movable(x.subscript) && isSuccessor(x.subscript.index)) {
      const folded = project(x.subscript, x.argument);
      if (!same(folded, x)) return readHead(folded, scope2, link);
    }
    if (base2.kind === "projection" && base2.subscript.level === 1 && !isZero(base2.argument) && same(baseOf(unit(terms(base2.argument)[0])), base2.subscript)) {
      const field = origin(base2.subscript), origin2 = firstIndex(field);
      if (movable(field)) {
        const prefix = readBeta(field, origin2, scope2);
        if (!prefix || !point2(prefix, beta2)) return;
        const path = spine(prefix), inner = path.findIndex((p) => at2(p.point, second2));
        const marker = scope2 || inner > 0 ? nested.slot : self;
        const high = readFactors(base2.argument, field, { marker: after(marker, 1) });
        const low = readSeriesExponent(difference(base2, log(x)), field, scope2, link);
        if (!high || !low) return;
        const tail2 = apply(marker, high);
        if (inner < 0) return apply(beta2, sum([prefix.argument, tail2, low]));
        if (path[inner + 1] && at2(path[inner + 1].point, beta2)) {
          const part = enclose(path, zero, inner + 2);
          return enclose(path, sum([part, tail2, low]), 0, inner + 1);
        }
      }
      if (x !== base2 || !same(unit(x.argument), x.subscript)) return;
      if (!scope2 && movable(origin2) && field.kind === "point" && field.level === 1 && compare(field, origin2) > 0) {
        const prefix = readBeta(origin2, origin2), factor2 = readIndexFactor(field, origin2);
        if (prefix && factor2) {
          const slots = multiple(apply(nested.slot), coefficient(x.argument));
          return apply(beta2, sum([prefix.argument, apply(second2, sum([factor2.argument, slots]))]));
        }
      }
    }
    if (compare(base2, initial2) < 0) {
      if (scope2 === nested) return readFactor(x, second2, scope2);
      if (compare(base2, edge2) > 0) return readHigherPoint(x, scope2);
      const y = readFactor(x, second2, scope2);
      if (y && (point2(y, self) || point2(y, second2))) return y;
      return;
    }
    return readBeta(x, firstIndex(base2), scope2, link);
  }
  var endsAtAlpha = (x) => name(leafOf(x)).level === alpha.level;
  function cutAtSecond(x) {
    if (movable(x) && compare(x.index, second2) >= 0 && compare(x.index, initial2) < 0)
      return point(2, second2);
    if (x.kind !== "power") return;
    const terms3 = terms(log(x));
    for (let i = 0; i < terms3.length; i++) {
      const term = terms3[i];
      if (compare(term, second2) < 0) break;
      const inner = compare(term, initial2) < 0 ? second2 : cutAtSecond(unit(term));
      if (inner) return omegaPower(add(...terms3.slice(0, i), inner));
    }
  }
  function readBound(head, read) {
    const terms3 = terms(head);
    if (!terms3.length || compare(terms3[0], initial2) < 0) return;
    let k = 0;
    while (k < terms3.length && compare(terms3[k], initial2) >= 0) k++;
    let outer, inside, n = k;
    const tail2 = terms3[k] && unit(terms3[k]), projected = tail2 && baseOf(tail2);
    if (projected && principal2(projected, third) && coefficient(terms3[k]) === 1n) {
      outer = join(terms3.slice(0, k));
      inside = add(projected.argument, difference(projected, log(tail2)));
      n++;
    } else {
      while (n < terms3.length && compare(terms3[n], third) >= 0) n++;
      inside = join(terms3.slice(0, n));
      if (n > k) outer = join(terms3.slice(0, k));
      for (let i = 0; i < k; i++) {
        const t = unit(terms3[i]), base2 = baseOf(t);
        if (!seriesArgument(firstIndex(base2))) continue;
        const cut2 = cutAtSecond(t);
        if (!cut2) continue;
        if (i + 1 < n || coefficient(terms3[i]) > 1n || !same(t, cut2))
          outer = join([...terms3.slice(0, i), cut2]);
        break;
      }
    }
    if (!outer) return;
    const prefix = readPlainPrefix(outer, read), inner = readPlainPrefix(inside, void 0, nested);
    if (!prefix || !inner || comparePoints(name(unit(terms(inner)[0])), second2) <= 0) return;
    const suffix = readFactors(join(terms3.slice(n)), second2);
    if (!suffix) return;
    return sum([prefix, apply(second2, inner), suffix]);
  }
  function readUpper(head) {
    const parts2 = terms(head);
    if (!parts2.length) return;
    const base2 = baseOf(unit(parts2[0]));
    if (!upperEdge(base2) && !(base2.kind === "point" && base2.level === 2 && base2.index.kind === "number" && compare(base2, third) > 0)) return;
    let k = 1;
    while (k < parts2.length && compare(parts2[k], third) >= 0) k++;
    const argument = join(parts2.slice(0, k));
    let first4 = readFactors(argument, second2);
    if (!first4) return;
    const owner = base2.level === 1 ? anchor(base2) : base2;
    const level = BigInt(owner.index.value);
    let next2 = zero;
    if (k < parts2.length && level === 3n) {
      const term = unit(parts2[k]), b = baseOf(term);
      if (principal2(b, third)) {
        const v = add(b.argument, difference(b, log(term)));
        if (compare(v, argument) > 0) {
          const low = readFactors(difference(argument, v), second2);
          if (!low || coefficient(parts2[k]) !== 1n) return;
          first4 = sum([first4, low]);
        } else {
          const inner = readFactors(v, second2);
          if (!inner) return;
          next2 = multiple(apply(second2, inner), coefficient(parts2[k]));
        }
        k++;
      }
    }
    const suffix = readFactors(join(parts2.slice(k)), second2);
    if (!suffix) return;
    for (let n = level - 1n; n > 1n; n--) first4 = apply(point(2, natural(n)), first4);
    return sum([first4, next2, suffix]);
  }
  function readIndexPrefix(head, read) {
    const parts2 = terms(head), first4 = parts2[0] && unit(parts2[0]);
    if (!first4 || compare(first4, initial2) < 0) return;
    const origin2 = firstIndex(first4);
    if (!movable(origin2)) return;
    const bound = nextIndex(origin2);
    if (compare(first4, bound) <= 0) return;
    let k = 0;
    while (k < parts2.length && compare(parts2[k], bound) >= 0) k++;
    const main = join(parts2.slice(0, k));
    const link = {};
    const prefix = readBeta(main, origin2, void 0, link);
    if (!prefix) return;
    const out = [prefix];
    if (k < parts2.length) {
      const term = unit(parts2[k]), b = baseOf(term);
      if (principal2(b, bound)) {
        const value = add(b.argument, difference(b, log(term)));
        if (compare(value, main) > 0) {
          const rest2 = readSeriesExponent(difference(main, value), origin2, void 0, link);
          if (!rest2 || coefficient(parts2[k]) !== 1n) return;
          out[0] = apply(beta2, sum([prefix.argument, rest2]));
        } else {
          const repeated2 = readBeta(value, origin2);
          if (!repeated2) return;
          out.push(multiple(repeated2, coefficient(parts2[k])));
        }
        k++;
      }
    }
    if (link.target) {
      const follower = readHead(link.target);
      if (!follower) return;
      out.push(follower);
    }
    if (k < parts2.length) {
      const tail2 = join(parts2.slice(k));
      const extra = compare(parts2[k], initial2) >= 0 ? readPlainPrefix(tail2, read) : readFactors(tail2, second2);
      if (!extra) return;
      out.push(extra);
    }
    return sum(out);
  }
  function indexCut(x, first4, repeated2, following) {
    if (movable(x) && movable(x.index)) {
      const origin2 = firstIndex(x.index);
      if (compare(x.index, nextIndex(origin2)) >= 0 || repeated2 || following && compare(following, nextIndex(origin2)) >= 0)
        return { origin: origin2, cut: point(2, origin2) };
    }
    if (x.kind !== "power" || !same(firstIndex(x), first4)) return;
    const shift = terms(log(x));
    for (let j = 0; j < shift.length; j++) {
      const factor2 = unit(shift[j]);
      const inner = indexCut(factor2, first4, coefficient(shift[j]) > 1n, shift[j + 1]);
      const field = factor2.kind !== "projection" ? factor2 : movable(factor2.subscript) ? factor2.subscript : same(factor2.argument, factor2.subscript) ? origin(factor2.subscript) : factor2;
      const origin2 = inner?.origin ?? firstIndex(field);
      if (!movable(origin2) || compare(origin2, first4) >= 0) continue;
      if (same(shift[j], origin2) && !repeated2 && (!following || compare(following, nextIndex(origin2)) < 0)) continue;
      return { origin: origin2, cut: omegaPower(add(...shift.slice(0, j), inner?.cut ?? origin2)) };
    }
  }
  function readIndexReturn(head, read) {
    const parts2 = terms(head);
    if (!parts2.length) return;
    const first4 = firstIndex(unit(parts2[0]));
    if (!movable(first4) || compare(first4, initial2) <= 0) return;
    for (let i = 0; i < parts2.length; i++) {
      const x = unit(parts2[i]), base2 = baseOf(x);
      const projected = base2.kind === "projection" && movable(base2.subscript) && isSuccessor(base2.subscript.index);
      const split3 = indexCut(x, first4, coefficient(parts2[i]) > 1n, parts2[i + 1]);
      const field = projected ? base2.subscript : base2.kind === "projection" && same(base2.subscript, base2.argument) ? origin(base2.subscript) : base2;
      const origin2 = split3?.origin ?? firstIndex(field), cut2 = split3?.cut;
      if (!movable(origin2) || !seriesArgument(origin2) || !i && !cut2) continue;
      const upper2 = nextIndex(origin2);
      if (compare(first4, upper2) <= 0 || !projected && compare(x, upper2) < 0) continue;
      const previous = cut2 ? join([...parts2.slice(0, i), cut2]) : join(parts2.slice(0, i));
      let k = i + 1, inside;
      if (projected && same(base2.subscript, upper2)) {
        if (coefficient(parts2[i]) !== 1n) return;
        inside = add(base2.argument, difference(base2, log(x)));
      } else {
        while (k < parts2.length && compare(parts2[k], upper2) >= 0) k++;
        inside = join(parts2.slice(0, k));
      }
      const terms3 = terms(inside);
      let end = terms3.length;
      while (end && compare(terms3[end - 1], upper2) < 0) end--;
      if (!end) return;
      const link = {};
      const main = readIndexSum(join(terms3.slice(0, end)), origin2, link);
      const low = readSeriesExponent(join(terms3.slice(end)), origin2, void 0, link);
      const start = readBeta(origin2, origin2);
      if (!main || !low || !start) return;
      const branch = apply(beta2, sum([start.argument, apply(second2, main), low]));
      const prefix = readPlainPrefix(previous, read, void 0, branch);
      if (!prefix) return;
      const follow = link.target ? readHead(link.target) : zero;
      const suffix = readPlainPrefix(join(parts2.slice(k)), read);
      if (!follow || !suffix) return;
      return sum([prefix, branch, follow, suffix]);
    }
  }
  function readPrefix(head, read, scope2) {
    if (!scope2) {
      const bound = readUpper(head) ?? readIndexReturn(head, read) ?? readIndexPrefix(head, read) ?? readBound(head, read);
      if (bound) return bound;
    }
    return readPlainPrefix(head, read, scope2);
  }
  function readPlainPrefix(head, read, scope2, following) {
    const out = [];
    let follow;
    for (const term of terms(head)) {
      const a = unit(term), link = {};
      let branch = readHead(a, scope2, link);
      if (!branch && !read) return;
      if (!branch) {
        const call3 = fromParameters(read(project(Omega, project(alpha, a))));
        if (!point2(call3, Omega) || !point2(call3.argument, alpha)) return;
        branch = call3.argument.argument;
        if (branch.kind !== "projected" || !higher(branch)) return;
      }
      if (!out.length && scope2 !== nested && !higher(branch)) return;
      if (follow && compare2(branch, follow) <= 0) out.push(follow);
      follow = void 0;
      const n = coefficient(term);
      if (n > 1n && principal2(a, beta2) && a.argument.kind === "sum" && (same(baseOf(a.argument.terms[1]), seriesEdge) || principal2(a.argument.terms[1], secondBeta) && compare(a.argument.terms[1].argument, a.argument.terms[0]) <= 0)) {
        const path = spine(branch), at3 = path.findIndex((p) => same(p.point, second2));
        if (at3 < 0) return;
        const body2 = enclose(path, zero, at3 + 1);
        if (!point2(body2, beta2)) return;
        out.push(enclose(path, multiple(body2, n), 0, at3));
      } else out.push(multiple(branch, n));
      if (link.target) {
        follow = readHead(link.target, scope2);
        if (!follow || !point2(follow, beta2)) return;
      }
    }
    if (follow && (!following || compare2(following, follow) <= 0)) out.push(follow);
    return sum(out);
  }
  function followingPoint(x, y, scope2) {
    if (!point2(x, beta2) || !point2(y, beta2) || !point2(leafOf(x), scope2?.slot ?? self)) return;
    const parts2 = exposed(y), next2 = betaBase2(parts2, scope2);
    if (next2) return { value: next2.base, whole: next2.i === parts2.length };
  }
  function prefixValue(t, scope2, final = true, render2) {
    const parts2 = terms(t), out = [];
    let consumed = false;
    for (let i = 0; i < parts2.length; i++) {
      const part = parts2[i], x = unit(part), n = coefficient(part) - BigInt(consumed);
      consumed = false;
      if (!n) continue;
      const open2 = final && i + 1 === parts2.length;
      if (!scope2 && out.length && aboveSecond(x) && compare(out[0], thirdEdge) >= 0) {
        const inside = prefixValue(x.argument, nested, open2);
        if (!inside || n !== 1n) return;
        if (compare(inside, add(...out, third)) < 0) out.push(collapse2(third, inside));
        else {
          out.length = 0;
          out.push(inside);
        }
        continue;
      }
      const link = !scope2?.current && i + 1 < parts2.length ? followingPoint(x, unit(parts2[i + 1]), scope2) : void 0;
      let v = headValue(x, scope2, open2, link, n === 1n ? out : void 0);
      if (!v && render2 && higher(x)) v = alphaBody(render2(root(x)));
      if (!v) return;
      if (!scope2 && n > 1n && point2(x, beta2) && movable(firstIndex(v)) && compare(v, nextIndex(firstIndex(v))) > 0) {
        out.push(v, multiple(collapse2(nextIndex(firstIndex(v)), v), n - 1n));
      } else if (!scope2 && n > 1n && aboveSecond(x) && compare(v, thirdEdge) >= 0) {
        out.push(v, multiple(collapse2(third, v), n - 1n));
      } else if (n > 1n && (open2 || point2(x, beta2))) {
        const earlier2 = headValue(x, scope2, false, scope2?.current ? void 0 : followingPoint(x, x, scope2));
        if (!earlier2) return;
        out.push(multiple(earlier2, n - 1n), v);
      } else out.push(multiple(v, n));
      consumed = link?.used && link.whole || false;
    }
    return add(...out);
  }
  function endsAt(t, s) {
    while (!isZero(t)) {
      const x = last(t);
      if (isZero(body(x))) return point2(x, s);
      t = body(x);
    }
    return false;
  }
  function writeLayer(tail2, head, scope2) {
    if (isZero(tail2)) return times(D2, omega);
    const parts2 = terms(tail2);
    let k = parts2.length;
    while (k && name(unit(parts2[k - 1])).level === 1 && !anchor(name(unit(parts2[k - 1])))) k--;
    const body2 = join(parts2.slice(0, k));
    if (!k) return;
    const argument = prefixValue(body2, scope2, k === parts2.length);
    if (!argument || compare(argument, third) < 0 || compare(argument, head) >= 0) return;
    let shift = factorExponent(parts2.slice(k), second2, scope2, true);
    if (!shift) return;
    if (parts2[k]?.kind === "number" && endsAt(body2, scope2.next)) shift = predecessor(shift);
    return times(collapse2(second2, argument), omegaPower(shift));
  }
  function readLayer(v, scope2, read) {
    const base2 = baseOf(v);
    if (!principal2(base2, second2)) return;
    const argument = readPrefix(base2.argument, read, scope2);
    if (!argument) return;
    const closes = !scope2.used && endsAt(argument, scope2.next);
    const shift = difference(base2, log(v));
    const extra = readFactors(shift, second2, scope2);
    if (!extra || terms(extra).some((t) => name(unit(t)).level !== 1)) return;
    const unit2 = closes && extra.kind === "number" ? one : zero;
    return sum([argument, unit2, extra]);
  }
  function writeReopened(term) {
    const path = spine(term);
    for (let i = 2; i + 1 < path.length; i++) {
      const x = path[i], y = path[i + 1];
      if (x.point.level !== 1 || y.point.level !== 2 || !at2(after(x.point, 2), y.point)) continue;
      const limit = enclose(path, sum([x.before, apply(y.point)]), 0, i - 1);
      const prefix = limit.argument.argument;
      if (comparePoints(name(last(prefix)), alpha) <= 0) continue;
      const head = prefixValue(prefix);
      if (!head) continue;
      const source2 = outside(spine(limit), i);
      if (source2 < 0 || !at2(after(path[source2].point, 1), x.point)) continue;
      let j = i;
      while (j + i + 1 < path.length && at2(path[j + i].point, after(path[j + source2].point, 1)) && path[j + i + 1].point.level === 2) j += i;
      const copies = multiple(collapse2(second2, head), BigInt(j / i - 1));
      const entry = add(head, copies);
      const next2 = path[j + source2] ? after(path[j + source2].point, 1) : spine(iterate2(limit, natural(j / i + 1), "alter")).at(-1).point;
      const slots = terms(enclose(path, zero, j + 1));
      let value = zero;
      for (let k = slots.length - 1; k >= 0; k--) {
        const slot = unit(slots[k]);
        if (!point2(slot, path[j + 1].point)) return;
        for (let n = coefficient(slots[k]); n > 0n; n--) {
          const scope2 = { current: path[j].point, next: next2, entry: add(entry, value) };
          const layer = writeLayer(slot.argument, head, scope2);
          if (!layer || !scope2.used && !isZero(value)) return;
          value = layer;
        }
      }
      return collapse2(Omega, collapse2(alpha, add(entry, value)));
    }
  }
  function readReopened(prefix, head, tail2, read) {
    if (!tail2.length || tail2.length > 2 || !endsAtAlpha(last(prefix))) return;
    const part = tail2.at(-1), v = unit(part), base2 = baseOf(v);
    const start = same(v, times(D2, omega)) && coefficient(part) === 1n;
    if (!start && !(principal2(base2, second2) && compare(base2.argument, head) < 0)) return;
    let n = 1n;
    if (tail2.length === 2) {
      const t = unit(tail2[0]);
      if (!principal2(t, second2) || !same(t.argument, head)) return;
      n += coefficient(tail2[0]);
    }
    const limit = root(prefix), width = spine(limit).length - 1;
    const copy = iterate2(limit, natural(n + 1n), "alter");
    const path = spine(copy), i = Number(n) * width;
    if (!path[i + 1] || path[i + 1].point.level !== 2) return;
    if (coefficient(part) !== 1n) return;
    const layers = [];
    const entry = add(head, ...tail2.slice(0, -1));
    let value = v;
    do {
      const scope2 = { current: path[i].point, next: path.at(-1).point, entry };
      const body2 = same(value, times(D2, omega)) ? zero : readLayer(value, scope2, read);
      if (!body2) return;
      append2(layers, apply(path[i + 1].point, body2));
      value = scope2.follow;
    } while (value);
    return parameters(enclose(path, join(layers), 0, i));
  }
  var selfOpening = { prefix: apply(self), base: collapse2(second2, second2) };
  function intervalOpening(prefix, base2) {
    const open2 = openEnd(apply(alpha, prefix)) ? replaceIndex(base2, Omega, true, true)?.value : void 0;
    return { prefix, base: base2, open: open2 };
  }
  function copiedPower(x, opening, final) {
    if (!point2(x, alpha)) return;
    const parts2 = exposed(x), { prefix, base: base2 } = opening;
    let i = 0;
    while (i < parts2.length && comparePoints(name(unit(parts2[i])), alpha) > 0) i++;
    if (!i || compare2(join(parts2.slice(0, i)), prefix)) return;
    if (final && i === parts2.length && opening.open) return opening.open;
    const exponent2 = [];
    for (; i < parts2.length; i++) {
      const part = parts2[i], child2 = unit(part);
      const open2 = final && i + 1 === parts2.length;
      const value = copiedPower(child2, opening, open2) ?? factorValue(child2, second2, void 0, open2);
      if (!value) return;
      exponent2.push(multiple(value, coefficient(part)));
    }
    return times(base2, omegaPower(add(...exponent2)));
  }
  function readCopiedPower(x, opening) {
    const { base: base2, prefix } = opening;
    if (opening.open && same(x, opening.open)) return apply(alpha, prefix);
    if (!same(baseOf(x), base2)) return;
    const children2 = [prefix];
    for (const part of terms(difference(base2, log(x)))) {
      const unit2 = unit(part);
      const child2 = readCopiedPower(unit2, opening) ?? readFactor(unit2, second2);
      if (!child2 || comparePoints(name(child2), alpha) > 0) return;
      children2.push(multiple(child2, coefficient(part)));
    }
    return apply(alpha, sum(children2));
  }
  function digitPower(digits2, closes, opening = selfOpening, final = true) {
    const e = add(...terms(digits2).map((t, k, all) => {
      const x = unit(t);
      if (point2(x, alpha) && coefficient(x.argument) > 1n && point2(unit(x.argument), self) && isZero(unit(x.argument).argument))
        return multiple(collapse2(second2, multiple(second2, coefficient(x.argument))), coefficient(t));
      if (opening) {
        const value = copiedPower(x, opening, final && k + 1 === all.length);
        if (value) return multiple(value, coefficient(t));
      }
      if (point2(x, alpha) && point2(x.argument, beta2)) {
        const value = betaValue(x.argument, void 0, true);
        if (value) return multiple(collapse2(second2, value), coefficient(t));
      }
      if (point2(x, alpha) && !isZero(x.argument)) {
        const children2 = exposed(x);
        let i = 0;
        while (i < children2.length && comparePoints(name(unit(children2[i])), alpha) > 0) i++;
        const open2 = final && k + 1 === all.length;
        if (!i && !(open2 && openEnd(x))) {
          const low = factorExponent(children2, second2, void 0, open2, alpha);
          if (low) return multiple(omegaPower(low), coefficient(t));
        }
        if (i && i < children2.length && point2(unit(children2[i]), alpha)) {
          const part = (items) => scalar(powers(apply(alpha, join(items))));
          const low = part(children2.slice(i));
          if (same(baseOf(low), D2))
            return multiple(times(part(children2.slice(0, i)), low), coefficient(t));
        }
      }
      return scalar(powers(t));
    }));
    return add(closes ? one : zero, closesDigit(digits2) ? successor(e) : e);
  }
  function readDigits(e, closes, readPowers, opening = selfOpening) {
    if (closes && isZero(e)) return;
    const power3 = closes ? difference(one, e) : e;
    const decode3 = (value) => sum(terms(value).map((t) => {
      const x = unit(t);
      if (principal2(x, second2) && coefficient(x.argument) > 1n && same(unit(x.argument), second2))
        return multiple(apply(alpha, multiple(selfOpening.prefix, coefficient(x.argument))), coefficient(t));
      if (opening) {
        const child2 = readCopiedPower(x, opening);
        if (child2) return multiple(child2, coefficient(t));
      }
      if (principal2(x, second2) && compare(x.argument, initial2) >= 0) {
        const head = readHead(x.argument);
        if (head && point2(head, beta2)) return multiple(apply(alpha, head), coefficient(t));
      }
      if (x.kind === "power") {
        const factors = terms(x.exponent);
        let i = 0;
        while (i < factors.length && compare(factors[i], self) >= 0) i++;
        if (i && i < factors.length && same(baseOf(unit(factors[i])), D2)) {
          const part = (items) => fromPowers(readPowers(omegaPower(join(items))));
          const high = part(factors.slice(0, i)), low = part(factors.slice(i));
          if (point2(high, alpha) && point2(low, alpha))
            return multiple(apply(alpha, sum([high.argument, low.argument])), coefficient(t));
        }
      }
      if (compare(x, selfOpening.base) < 0) {
        const factors = readFactors(log(x), second2);
        if (factors && terms(factors).every((f) => comparePoints(name(unit(f)), alpha) <= 0))
          return multiple(apply(alpha, factors), coefficient(t));
      }
      return fromPowers(readPowers(t));
    }));
    const digits2 = decode3(power3);
    if (!closesDigit(digits2)) return digits2;
    if (isSuccessor(power3)) return decode3(predecessor(power3));
  }
  var firstFixed = times(edge2, second2);
  var firstInaccessible2 = power(edge2, natural(2));
  var fixed = (x) => x.kind === "indexed" && x.name === "OFP";
  var inaccessible2 = (x) => x.kind === "indexed" && x.name === "I";
  function foldedPower(x) {
    if (!principal2(x, second2) && !inaccessible2(x)) return;
    const arg = secondArgument(x);
    if (!arg || arg.kind !== "power" || !same(baseOf(arg), edge2)) return;
    const { quotient, rest: rest2 } = divide(log(arg), edge2);
    if (!isZero(rest2) || !isSuccessor(quotient) || isOne(quotient)) return;
    return times(power(edge2, predecessor(quotient)), second2);
  }
  function openSelfCopy(digits2, power3) {
    const first4 = apply(alpha, sum([selfOpening.prefix, digits2]));
    if (!openEnd(first4)) return;
    const bound = rebind(first4, { point: Omega, image: lower });
    const path = spine(bound), end = path.at(-1);
    if (!at2(end.point, after(lower, 1))) return;
    const free = enclose(path, sum([end.before, apply(lower)]), 0, path.length - 2);
    const open2 = times(selfOpening.base, omegaPower(digitPower(digits2, false)));
    const fill = (tail2) => replaceIndex(open2, collapse2(alpha, add(second2, power3, tail2)), false)?.value;
    return { free, bound, open: open2, fill };
  }
  function selfSummands(slot) {
    let host = Omega;
    const values = [];
    while (slot) {
      host = after(host, 1);
      if (!point2(slot, host) || !point2(slot.argument, alpha)) return;
      const parts2 = exposed(slot.argument);
      if (!parts2.length) return;
      const tail2 = parts2.at(-1);
      slot = point2(tail2, after(host, 1)) ? tail2 : void 0;
      const close2 = isOne(tail2);
      const inner = apply(alpha, join(slot || close2 ? parts2.slice(0, -1) : parts2));
      const local = rebind(inner, { point: host, image: Omega }).argument;
      const [head, ...digits2] = terms(local);
      if (!head || !point2(head, self) || !isZero(head.argument) || digits2.some((d) => !point2(unit(d), alpha))) return;
      if (!slot && openEnd(apply(alpha, local)) !== close2) return;
      values.push(times(selfOpening.base, omegaPower(digitPower(join(digits2), false, selfOpening, false))));
    }
    return add(...values);
  }
  function readSelfSum(parts2, readPowers) {
    const copies = [];
    let host = Omega, close2;
    for (const part of parts2) {
      const shift = difference(selfOpening.base, log(unit(part)));
      const digits2 = readDigits(shift, false, readPowers);
      if (!digits2) return;
      const body3 = sum([selfOpening.prefix, digits2]);
      const item = apply(alpha, body3);
      close2 = openEnd(item);
      if (close2 && !copies.length && parts2.length === 2 && coefficient(part) === 1n) {
        const copy = openSelfCopy(digits2, part);
        if (copy) {
          const extra = parts2[1], next2 = copy.fill(D2), follow = copy.fill(zero);
          const continued = follow && same(extra, follow);
          const inner = next2 && same(extra, next2) ? copy.bound : continued || same(extra, copy.open) ? copy.free : void 0;
          if (inner) {
            const current = apply(alpha, sum([body3, apply(lower, inner)]));
            const tail2 = continued ? apply(alpha, sum([body3, one])) : zero;
            return parameters(apply(Omega, sum([current, tail2])));
          }
        }
      }
      if (!close2 && parts2.length === 1) {
        const limit = root(sum([body3, apply(alpha)]));
        return parameters(iterate2(limit, natural(coefficient(part))));
      }
      for (let n = coefficient(part); n > 0n; n--) {
        copies.push({ host, body: rebind(item, { point: Omega, image: host }).argument });
        host = after(host, 1);
      }
    }
    let { body: body2, host: outer } = copies.pop();
    if (close2) body2 = sum([body2, one]);
    while (copies.length) {
      const parent = copies.pop();
      body2 = sum([parent.body, apply(outer, apply(alpha, body2))]);
      outer = parent.host;
    }
    return parameters(root(body2));
  }
  function replaceDigitEnd(digits2, replace) {
    const path = spine(digits2);
    let i = 1;
    while (i < path.length && at2(path[i].point, alpha)) i++;
    if (i === path.length) i--;
    if (i < 1 || !at2(path[0].point, alpha)) return;
    const next2 = replace(apply(path[i].point, enclose(path, zero, i + 1)));
    if (next2) return enclose(path, sum([path[i].before, next2]), 0, i - 1);
  }
  function writeCrossing(digits2) {
    let extra;
    const before = replaceDigitEnd(digits2, (slot) => {
      if (!point2(slot, lower) || !point2(slot.argument, alpha)) return;
      extra = isZero(slot.argument.argument) ? times(D2, omega) : selfSummands(slot);
      if (extra) return apply(alpha);
    });
    if (!before) return;
    const shift = predecessor(digitPower(before, false));
    return add(second2, times(selfOpening.base, omegaPower(shift)), extra);
  }
  function readCrossing(shift, extra, readPowers) {
    const before = readDigits(successor(shift), false, readPowers);
    if (!before || !closesDigit(before)) return;
    let child2;
    if (same(extra, times(D2, omega))) child2 = apply(alpha);
    else if (same(baseOf(extra), selfOpening.base)) {
      const power3 = difference(selfOpening.base, log(extra));
      const digits3 = readDigits(power3, false, readPowers);
      if (!digits3) return;
      child2 = apply(alpha, sum([selfOpening.prefix, digits3]));
      const open2 = openEnd(child2);
      child2 = rebind(child2, { point: Omega, image: lower });
      if (open2) child2 = apply(alpha, sum([child2.argument, one]));
    }
    if (!child2) return;
    const digits2 = replaceDigitEnd(before, (x) => point2(x, alpha) && isZero(x.argument) && apply(lower, child2));
    if (digits2) return parameters(root(sum([selfOpening.prefix, digits2])));
  }
  function writeInterval(xs) {
    let i = 0, base2, closes = false;
    const first4 = unit(xs[0]);
    if (point2(first4, self)) {
      if (coefficient(xs[0]) !== 1n) return;
      if (point2(first4.argument, nextSelf2) || point2(first4.argument, second2)) {
        if (xs.length !== 1 || !isZero(first4.argument.argument)) return;
        return add(self, point2(first4.argument, nextSelf2) ? D2 : times(D2, omega));
      }
      if (!isZero(first4.argument)) return;
      base2 = second2;
      i++;
    } else if (point2(first4, second2)) {
      const parts2 = [];
      while (i < xs.length && point2(unit(xs[i]), second2)) {
        const t = unit(xs[i]);
        if (!isZero(t.argument) && comparePoints(name(unit(exposed(t)[0])), second2) > 0) return;
        const v = factorValue(t, second2, void 0, i + 1 === xs.length);
        if (!v || compare(v, edge2) < 0) return;
        parts2.push(multiple(v, coefficient(xs[i])));
        i++;
      }
      const argument = add(...parts2);
      base2 = project(second2, argument);
      closes = endsAtAlpha(unit(xs[i - 1]));
      if (i === xs.length && !closes && fixed(base2)) {
        const { quotient, rest: rest3 } = divide(argument, firstInaccessible2);
        if (same(rest3, firstFixed)) base2 = project(second2, times(firstInaccessible2, successor(quotient)));
      }
    } else return;
    let j = i;
    while (j < xs.length && point2(unit(xs[j]), alpha)) j++;
    if (j < xs.length && comparePoints(name(unit(xs[j])), alpha) > 0) return;
    const opening = same(base2, second2) ? selfOpening : intervalOpening(join(xs.slice(0, i)), base2);
    const digits2 = join(xs.slice(i, j));
    if (opening === selfOpening && i < j && j === xs.length && !isZero(unit(xs[j - 1]).argument)) {
      const crossing = writeCrossing(digits2);
      if (crossing) return crossing;
    }
    const shift = digitPower(digits2, closes, opening, j === xs.length);
    if (opening === selfOpening && j + 1 === xs.length && point2(xs[j], lower)) {
      const first5 = times(opening.base, omegaPower(shift));
      const copy = openSelfCopy(digits2, first5);
      if (copy) {
        const inner = xs[j].argument;
        if (!compare2(inner, copy.free)) return add(base2, first5, copy.open);
        if (!compare2(inner, copy.bound)) {
          const end = copy.fill(D2);
          if (end) return add(base2, first5, end);
        }
      }
      const extra = selfSummands(xs[j]);
      if (extra) return add(base2, first5, extra);
    }
    const rest2 = scalar(parameters(join(xs.slice(j))));
    if (isZero(shift)) return add(base2, rest2);
    const power3 = times(opening.base, omegaPower(shift));
    return opening === selfOpening ? add(base2, power3, rest2) : add(power3, rest2);
  }
  function readInterval(body2, readPowers, readRest) {
    const parts2 = terms(body2), term = parts2[0];
    if (!term || coefficient(term) !== 1n) return;
    const base2 = baseOf(term), shift = difference(base2, log(term));
    let prefix, closes = false;
    if (same(base2, second2)) prefix = apply(self);
    else {
      if (compare(base2, self) < 0 || compare(base2, second2) >= 0) return;
      let argument = secondArgument(base2);
      if (!argument || compare(argument, edge2) < 0) return;
      if (parts2.length === 1 && isZero(shift) && principal2(base2, second2))
        argument = foldedPower(base2) ?? argument;
      if (inaccessible2(base2) && isZero(shift)) {
        const { quotient, rest: rest3 } = divide(argument, firstInaccessible2);
        if (isSuccessor(quotient) && isZero(rest3))
          argument = add(times(firstInaccessible2, predecessor(quotient)), firstFixed);
      }
      prefix = readFactors(argument, second2);
      if (!prefix || terms(prefix).some((t) => !point2(unit(t), second2))) return;
      closes = endsAtAlpha(last(prefix));
      if (closes && isZero(shift) && same(base2, self)) {
        const rest3 = join(parts2.slice(1));
        const next2 = same(rest3, times(D2, omega)) ? second2 : isZero(rest3) || same(rest3, D2) || same(rest3, alpha) ? nextSelf2 : void 0;
        if (next2) return parameters(root(apply(self, apply(next2))));
      }
    }
    if (same(term, second2) && parts2.length === 3 && same(baseOf(parts2[1]), selfOpening.base)) {
      const power3 = difference(selfOpening.base, log(parts2[1]));
      if (!isSuccessor(power3) && compare(power3, D2) >= 0) {
        const crossing = readCrossing(power3, parts2[2], readPowers);
        if (crossing) return crossing;
      }
    }
    if (same(term, second2) && parts2.length > 1 && (parts2.length > 2 || coefficient(parts2[1]) > 1n) && parts2.slice(1).every((t) => same(baseOf(unit(t)), selfOpening.base)))
      return readSelfSum(parts2.slice(1), readPowers);
    const returned = same(term, second2) && parts2.length > 1 && coefficient(parts2[1]) === 1n && same(baseOf(parts2[1]), selfOpening.base);
    const digits2 = returned ? readDigits(difference(selfOpening.base, log(parts2[1])), false, readPowers, selfOpening) : readDigits(shift, closes, readPowers, intervalOpening(prefix, base2));
    if (!digits2) return;
    const rest2 = readRest(join(parts2.slice(returned ? 2 : 1)));
    const before = parameters(root(sum([prefix, digits2])));
    return call2(Omega, call2(alpha, sum2([before.argument.argument, rest2])));
  }
  function writeReturn(term, render2) {
    if (!point2(term, Omega) || !point2(term.argument, alpha)) return;
    const product2 = writeProduct(term, render2);
    if (product2) return product2;
    const xs = exposed(term.argument);
    if (!xs.length) return;
    if (!higher(xs[0])) {
      const value2 = writeInterval(xs);
      if (value2) return collapse2(Omega, collapse2(alpha, value2));
      return;
    }
    const reopened = writeReopened(term);
    if (reopened) return reopened;
    let i = 0;
    while (i < xs.length && comparePoints(name(unit(xs[i])), alpha) > 0) i++;
    const head = prefixValue(join(xs.slice(0, i)), void 0, i === xs.length, xs.length > 1 ? render2 : void 0);
    if (!head) return;
    const closes = endsAtAlpha(unit(xs[i - 1]));
    let j = i;
    while (j < xs.length && point2(unit(xs[j]), alpha)) j++;
    let value = zero;
    if (i < j || closes) {
      const digits2 = join(xs.slice(i, j));
      const exponent2 = digitPower(digits2, closes);
      const tail2 = terms(exponent2).at(-1);
      const finite = tail2?.kind === "number" ? tail2 : zero;
      const high = isZero(finite) ? exponent2 : join(terms(exponent2).slice(0, -1));
      value = times(collapse2(second2, add(head, high)), omegaPower(finite));
    }
    const n = j + 1 === xs.length && repeated(xs[j], true);
    if (n && !isOmega(n)) {
      value = isZero(value) ? multiple(collapse2(second2, head), BigInt(n.value) - 1n) : multiple(value, BigInt(n.value));
      j++;
    }
    const rest2 = scalar(parameters(join(xs.slice(j))));
    return collapse2(Omega, collapse2(alpha, add(head, value, rest2)));
  }
  function sameEndpoint(head, value) {
    if (same(head, value)) return true;
    const left = [];
    let parts2 = terms(value);
    while (parts2.at(-1)?.kind === "power") {
      left.push(join(parts2.slice(0, -1)));
      parts2 = terms(parts2.at(-1).exponent);
    }
    const last2 = parts2.at(-1);
    if (!left.length || last2?.kind !== "projection" || !same(last2.subscript, last2.argument)) return false;
    const bound = last2.subscript;
    if (bound.kind !== "point" || bound.level !== 1 || !movable(anchor(bound) ?? zero)) return false;
    let folded = add(join(parts2.slice(0, -1)), bound);
    while (left.length) folded = add(left.pop(), omegaPower(folded));
    return same(head, folded);
  }
  function readReturn(x, read, readPowers, readRest) {
    const body2 = alphaBody(x);
    if (!body2) return;
    if (compare(body2, edge2) <= 0) return readInterval(body2, readPowers, readRest);
    const a = terms(body2);
    let i = 0;
    while (i < a.length && compare(unit(a[i]), second2) >= 0) i++;
    if (!i) return;
    const head = join(a.slice(0, i));
    let prefix = readPrefix(head, read);
    if (!prefix) return;
    const t = a[i] && unit(a[i]), base2 = t && baseOf(t);
    const projected = base2 && principal2(base2, second2) && baseOf(scopedProject(second2, head));
    const start = projected && principal2(projected, second2) ? projected.argument : head;
    const returned = base2 && principal2(base2, second2) && compare(base2.argument, start) >= 0;
    if (!returned) {
      const reopened = readReopened(prefix, head, a.slice(i), read);
      if (reopened) return reopened;
    }
    if (!returned && endsAtAlpha(last(prefix)) && readHead(unit(a[i - 1]))) {
      const path = spine(prefix), leaf = path.at(-1);
      if (leaf.point.level === 2 && leaf.point.index.kind === "number" && !isOne(leaf.point.index)) {
        const owner = point(2, predecessor(leaf.point.index));
        const marker = after(owner, 1);
        const end = apply(marker, apply(after(marker, 1)));
        const start2 = enclose(path, sum([leaf.before, end]), 0, path.length - 2);
        const value = prefixValue(start2);
        if (value && sameEndpoint(head, value)) prefix = start2;
      }
    }
    const closes = endsAtAlpha(last(prefix));
    let digits2 = zero;
    if (returned) {
      const e = add(difference(start, base2.argument), difference(base2, log(t)));
      const empty2 = !closes && isZero(e);
      if (!empty2) digits2 = readDigits(e, closes, readPowers);
      if (!digits2) return;
      if (empty2 || coefficient(a[i]) > 1n) {
        if (i + 1 !== a.length) return;
        const limit = root(sum([prefix, digits2, apply(alpha)]));
        return parameters(iterate2(limit, natural(coefficient(a[i]) + BigInt(empty2))));
      }
      i++;
    } else if (closes) return;
    const outer = readRest(join(a.slice(i)));
    const before = parameters(root(sum([prefix, digits2])));
    return call2(Omega, call2(alpha, sum2([before.argument.argument, outer])));
  }

  // ../src/Reading.mjs
  function arithmetic(x, build) {
    const todo = [{ x }], done = /* @__PURE__ */ new Map();
    while (todo.length) {
      const job = todo.at(-1), t = job.x;
      if (t.kind === "number" || done.has(t)) {
        todo.pop();
        if (t.kind === "number") done.set(t, t);
        continue;
      }
      if (!job.children) {
        if (t.kind === "sum") job.children = t.terms;
        else if (t.kind === "multiple") job.children = [t.unit];
        else if (build && t.kind === "power") job.children = [t.exponent];
        else if (!build && t.kind === "projected" && atStart(t.subscript))
          job.children = [t.argument];
        else return;
        for (const child2 of job.children) todo.push({ x: child2 });
      } else {
        todo.pop();
        const value = done.get(job.children[0]);
        if (t.kind === "sum") done.set(t, join(job.children.map((k) => done.get(k))));
        else if (t.kind === "multiple") done.set(t, multiple(value, coefficient(t)));
        else done.set(t, build ? build(Omega, value) : omegaPower(value));
      }
    }
    return done.get(x);
  }
  function enumeration(value) {
    const stack = [], roots = [];
    function close2() {
      const x = stack.pop(), parent = stack.at(-1);
      const b = sum2(x.body);
      let v;
      if (!x.marker) v = call2(x.s, b);
      else if (!parent.marker) {
        let i = sum2(x.index);
        if (i.kind === "number") i = successor(i);
        else if (x.large) i = sum2([i, one]);
        v = call2(x.s, sum2([factor(D2, i), b]));
      } else if (!stack.at(-2)?.marker) {
        if (compare3(b, D2) >= 0) parent.large = true;
        parent.index.push(multiple(power2(b), x.n));
        return;
      } else v = factor(D2, b);
      (parent?.body ?? roots).push(multiple(v, x.n));
    }
    for (const p of expandIndices(value)) {
      while (stack.length > p.depth) close2();
      stack.push({ s: p.point, n: p.copies ?? 1n, marker: p.point.level === 2, body: [], index: [] });
    }
    while (stack.length) close2();
    return sum2(roots);
  }
  var firstSelf2 = project(Omega, project(alpha, second2));
  var beforeSecond = project(self, self);
  var alphaLimit = point(2, omega);
  var next = boundary2(first(3), 2);
  var third2 = point(2, natural(3));
  var omegaAfterSecond = point(1, add(second2, natural(2)));
  var omegaAfterFirst = point(1, add(alpha, natural(3)));
  var first3 = (t) => unit(terms(t)[0]);
  var rest = (x, b) => difference(b, log(x));
  var unsupported = () => {
    throw new SyntaxError("需要写明此处的投影参数");
  };
  function terms2(x, read) {
    return sum2(terms(x).map((t) => multiple(read(unit(t)), coefficient(t))));
  }
  function regular3(x) {
    if (isOne(x)) return one;
    const b = baseOf(x);
    if (isOmega(b)) return call2(Omega, terms2(log(x), regular3));
    if (b.kind === "point" && b.level === 1 && b.index.kind === "number")
      return call2(point(1, successor(b.index)), terms2(rest(x, b), regular3));
    if (same(x, self)) return call2(second2, edge2);
    if (b.kind === "point" && b.level === 1 && compare(b, D2) < 0) {
      const v = enumeration(project(Omega, x));
      if (v.kind === "projection" && same(v.subscript, Omega)) return v.argument;
      return unsupported();
    }
    if (b.kind !== "projection") return unsupported();
    const s = b.subscript, t = add(b.argument, rest(x, b));
    if (same(s, alpha)) return atAlpha(t);
    if (same(s, self) || same(s, edge2)) {
      if (compare(t, s) < 0) return unsupported();
      if (same(s, edge2) && compare(t, omegaAfterSecond) >= 0) {
        const shifted2 = mapArithmetic(t, (z) => same(z, second2) ? alpha : z);
        return call2(s, sum2([s, indexTerm(shifted2, self)]));
      }
      return call2(s, sum2([s, terms2(difference(s, t), regular3)]));
    }
    return call2(s, terms2(t, regular3));
  }
  function exponentTerm(x) {
    if (compare(x, D2) < 0) return regular3(x);
    if (compare(x, beforeSecond) < 0)
      return factor(D2, terms2(difference(D2, log(x)), exponentTerm));
    if (same(x, second2) || same(x, beforeSecond)) return beforeSecond;
    if (compare(x, self) < 0) return regular3(x);
    const body2 = secondArgument(x);
    if (body2 && compare(body2, point(2, omega)) >= 0 && x.kind === "projection" && same(x.subscript, second2)) return atAlpha(body2).argument;
    if (body2 && compare(body2, edge2) >= 0)
      return call2(second2, series(body2, edge2));
    return unsupported();
  }
  function readExponent(x) {
    const called = !isZero(x) && compare(first3(x), beforeSecond) >= 0;
    return terms2(x, (t) => called && same(t, D2) ? call2(alpha, factor(D2, one)) : exponentTerm(t));
  }
  function indexTerm(x, weight2) {
    if (compare(x, weight2) >= 0) {
      const e = difference(weight2, log(x));
      if (same(e, x)) {
        if (weight2 === self && same(x, point(1, add(alpha, omega))))
          return call2(second2, factor(edge2, one));
        if (weight2 === self && same(x, omegaAfterFirst)) return call2(x, x);
        if (weight2 === edge2 && same(x, third2)) return call2(omegaAfterSecond, omegaAfterSecond);
        if (weight2 === edge2 && same(x, omegaAfterSecond)) return call2(third2, boundary2(third2, 1));
        return unsupported();
      }
      return factor(weight2, terms2(e, (t) => indexTerm(t, weight2)));
    }
    if (weight2 === edge2 && compare(x, second2) >= 0) return regular3(x);
    return exponentTerm(x);
  }
  function risingIndex(b) {
    if (b.kind !== "point" || b.level !== 1 || b.index.kind !== "sum") return;
    const [a, n] = b.index.terms;
    if (b.index.terms.length !== 2 || a.kind !== "point" || a.level !== 2 || a.index.kind !== "number" || isOne(a.index) || !same(n, natural(2))) return;
    let t = zero;
    for (let k = BigInt(a.index.value) + 1n; k > 2n; k--) {
      const s = point(2, natural(k));
      t = call2(s, sum2([boundary2(s, 1), t]));
    }
    return t;
  }
  function raisedIndex(x, weight2) {
    const b = baseOf(x);
    if (compare(b, weight2) <= 0) return;
    if (weight2 === edge2) {
      const higher2 = risingIndex(b);
      if (higher2 && same(b, x)) return higher2;
    }
    if (weight2 === self && !same(b, x) && b.kind === "point" && b.level === 1) {
      const lead = indexTerm(b, weight2);
      if (lead.kind === "projection")
        return call2(lead.subscript, sum2([lead.argument, terms2(rest(x, b), (u) => same(u, D2) ? call2(alpha, factor(D2, one)) : regular3(u))]));
    }
  }
  function series(t, weight2) {
    if (compare(t, weight2) < 0) return unsupported();
    return terms2(t, (x) => {
      if (compare(x, weight2) >= 0)
        return factor(weight2, raisedIndex(x, weight2) ?? terms2(difference(weight2, log(x)), (u) => indexTerm(u, weight2)));
      if (weight2 === edge2 && compare(x, second2) >= 0) return regular3(x);
      return power2(readExponent(log(x)));
    });
  }
  function atAlpha(t) {
    const a = first3(t), b = baseOf(a), tail2 = join(terms(t).slice(1));
    let main;
    if (same(b, alphaLimit)) {
      const r = rest(a, b);
      const body2 = same(r, successor(D2)) ? call2(alpha, factor(D2, one)) : terms2(r, regular3);
      main = call2(first(3), sum2([factor(next, one), body2]));
    } else if (same(b, third2) || b.kind === "point" && b.level === 1 && compare(b, edge2) > 0) {
      main = call2(second2, series(a, edge2));
    } else if (same(b, second2) || b.kind === "projection" && same(b.subscript, self)) {
      const suffix = same(b, second2) ? mapArithmetic(rest(a, b), (z) => same(z, second2) ? beforeSecond : z) : rest(a, b);
      const u = add(same(b, second2) ? self : b.argument, suffix);
      main = call2(self, series(u, self));
    } else {
      const u = secondArgument(a);
      if (!u) return unsupported();
      if (compare(u, edge2) < 0) {
        const shifted2 = mapArithmetic(u, (z) => same(z, second2) ? self : z);
        main = call2(self, series(shifted2, self));
      } else main = call2(second2, series(u, edge2));
    }
    return call2(alpha, sum2([multiple(main, coefficient(terms(t)[0])), terms2(tail2, regular3)]));
  }
  function ordinary(x) {
    if (x.kind === "power") {
      const v = arithmetic(x, call2);
      if (v) return v;
    }
    if (compare(x, firstSelf2) < 0) return enumeration(x);
    return diagonal4(x) ?? regular3(x);
  }
  function returnExponent(t) {
    const base2 = baseOf(t);
    if (same(base2, self) || same(base2, beforeSecond)) {
      const s = same(base2, self) ? second2 : self;
      const start = s === second2 ? edge2 : self;
      const children2 = terms2(rest(t, base2), (x) => same(x, D2) ? call2(alpha, factor(D2, one)) : returnExponent(x));
      return call2(s, sum2([start, children2]));
    }
    return exponentTerm(t);
  }
  function withReturns(x) {
    if (x.kind === "power") {
      const b = baseOf(x);
      if (b.kind === "projection" && same(b.subscript, Omega) && compare(b, firstSelf2) >= 0) {
        const part = principal3(b);
        if (part.kind === "projection" && same(part.subscript, Omega))
          return call2(Omega, sum2([part.argument, terms2(rest(x, b), regular3)]));
      }
    }
    if (x.kind === "projection" && same(x.subscript, Omega) && (x.argument.kind === "sum" || x.argument.kind === "multiple")) {
      const a = terms2(x.argument, (t) => {
        if (compare(t, project(alpha, second2)) < 0) return regular3(t);
        const part = principal3(project(Omega, t));
        if (part.kind === "projection" && same(part.subscript, Omega)) return part.argument;
        return regular3(t);
      });
      return call2(Omega, a);
    }
    const opened = readReturn(
      x,
      ordinary,
      (e) => terms2(e, (t) => {
        const exponent2 = log(t), called = compare(exponent2, beforeSecond) >= 0;
        return power2(terms2(exponent2, (u) => called && same(u, D2) ? call2(alpha, factor(D2, one)) : returnExponent(u)));
      }),
      (rest2) => terms2(rest2, regular3)
    );
    return opened ?? ordinary(x);
  }
  function principal3(x) {
    if (compare(x, firstSelf2) < 0) return ordinary(x);
    try {
      const lifted = readLifted(x, withReturns);
      if (lifted) return lifted;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
    }
    try {
      return withReturns(x);
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
      return ordinary(x);
    }
  }
  function diagonal4(x) {
    let level = 0, t = x;
    while (t.kind === "projection" && t.subscript.level === level + 1 && isOne(t.subscript.index)) {
      level++;
      t = t.argument;
    }
    if (!level || t.kind !== "point" || t.level !== level || !isOmega(t.index)) return;
    let body2 = zero;
    for (let k = level + 1; k >= 1; k--) {
      const s = first(k);
      if (k > 2 || k === 2 && isZero(body2)) body2 = sum2([factor(boundary2(s, k - 1), one), body2]);
      body2 = call2(s, body2);
    }
    return body2;
  }
  function writtenOut(x) {
    if (x === upper) return true;
    const todo = [{ v: x, calls: true }];
    while (todo.length) {
      const { v: a, calls } = todo.pop();
      for (const t of terms(a)) {
        const u = unit(t);
        if (isOne(u)) continue;
        if (u.kind !== "projection") {
          if (calls || !isOne(base(u)) && !regular2(base(u))) return false;
          if (u.kind === "factor") todo.push({ v: u.exponent });
          continue;
        }
        const s = u.subscript;
        if (!regular2(s)) return false;
        if (calls && same(s, alpha)) {
          const h = first3(u.argument);
          if (!h || !(h.kind === "factor" && same(h.base, D2) || h.kind === "projection")) return false;
          if (h.kind === "projection" && same(h.subscript, first(3))) {
            const v = first3(h.argument);
            if (v?.kind !== "factor" || !same(v.base, boundary2(h.subscript, 2)) || !isOne(v.exponent)) return false;
          }
          if (h.kind === "projection" && (same(h.subscript, second2) || same(h.subscript, self))) {
            const v = first3(h.argument);
            const b = same(h.subscript, second2) ? edge2 : self;
            if (!v || v.kind === "projection" || !same(base(v), b)) return false;
          }
        }
        todo.push({ v: u.argument, calls: calls && s.level === 1 && s.index.kind === "number" });
      }
    }
    return true;
  }
  function readFull(text, reading = {}) {
    try {
      const v = readLiftedFull(text, writtenOut, reading);
      if (!v) return;
      const d = diagonal4(v);
      if (d) return d;
      if (!writtenOut(v)) return;
      if (reading.merged) {
        if (reading.replacement?.index.kind === "number") {
          try {
            const other = readShort(text), t2 = fromParameters(other);
            if (!compare3(parameters(t2), other)) {
              reading.term = t2;
              return other;
            }
          } catch (e) {
            if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
          }
        }
        const t = fromParameters(v);
        if (compare3(parameters(t), v)) return;
        reading.term = t;
      }
      return v;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
    }
  }
  var parseBound = (text) => parse(text, { project: scopedProject });
  function readShort(text) {
    const x = parseBound(text);
    return x === upper ? x : terms2(x, principal3);
  }
  function readValue(text, reading) {
    return readFull(text, reading) ?? readShort(text);
  }

  // ../src/Surface.mjs
  var firstReturn = project(Omega, project(alpha, point(2, natural(2))));
  function isClosed(t) {
    if (isTop(t)) return true;
    return terms(t).every((x) => x.kind === "number" || unit(x).kind === "projected");
  }
  function firstFamilies(t) {
    let a = t, level = 0;
    while (a.kind === "projected" && a.subscript.level === level + 1 && isOne(a.subscript.index)) {
      level++;
      a = a.argument;
    }
    if (!isZero(a) || level < 2) return;
    let argument = point(level - 1, omega);
    while (--level) argument = { kind: "projection", subscript: first(level), argument };
    return argument;
  }
  function higherBranch(t) {
    const first4 = unit(terms(t.argument)[0]);
    const inner = terms(body(first4))[0];
    return name(first4).level > 1 && inner && comparePoints(name(unit(inner)), name(first4)) > 0;
  }
  function compactPrincipal(t, context) {
    const end = firstFamilies(t);
    if (end) return end;
    const high = higherBranch(t);
    const nodes = occurrences(t, !high, () => context.inputLength?.() ?? Math.max(sourceSize(t), literal(t).length));
    return high ? forward(nodes, context) : lowForward(nodes);
  }
  var earlier = (context) => context.expose || context.raised ? {} : context;
  function compact2(t, context = {}) {
    if (isTop(t)) return upper;
    const direct = arithmetic(t);
    if (direct) return direct;
    const parts2 = terms(t), prefix = earlier(context);
    return join(parts2.map((x, i) => x.kind === "number" ? x : multiple(compactPrincipal(unit(x), i === parts2.length - 1 ? context : prefix), coefficient(x))));
  }
  function expand(x, context = {}) {
    if (isTop(x)) return upper;
    const direct = arithmetic(x, apply);
    if (direct) return direct;
    const parts2 = [], items = terms(x), prefix = earlier(context);
    for (let i = 0; i < items.length; i++) {
      const t = items[i];
      const u = unit(t);
      const simple = isOne(u) ? u : u.kind === "power" ? arithmetic(u, apply) : void 0;
      const local = i === items.length - 1 ? context : prefix;
      const call3 = simple ?? (compare(u, firstReturn) < 0 ? lowInverse(u) : inverse(u, local));
      if (call3.kind !== "projected" && !isOne(call3)) throw new RangeError("未得到单个主投影项");
      append2(parts2, multiple(call3, coefficient(t)));
    }
    return join(parts2);
  }
  function readSpelling(x, context) {
    context.inputLength ??= () => print(x).length;
    const term = expand(x, context);
    if (!same(compact2(term, context), x)) throw new RangeError("化简式不能在原作用域中还原");
    return term;
  }
  function fromFormula(x, context = {}) {
    if (isClosed(x)) return x;
    if (compare(x, firstReturn) > 0) {
      try {
        return readSpelling(x, context.relative ? context : { relative: true });
      } catch (e) {
        if (!(e instanceof SyntaxError || e instanceof RangeError)) throw e;
      }
    }
    try {
      return readSpelling(x, context.relative ? {} : context);
    } catch (error) {
      if (!(error instanceof SyntaxError || error instanceof RangeError)) throw error;
      try {
        const folded = align(x);
        if (folded) return folded;
      } catch (other) {
        if (!(other instanceof SyntaxError || other instanceof RangeError)) throw other;
        error = other;
      }
      for (const reading of [{ expose: true }, { raised: true }]) {
        try {
          return readSpelling(x, reading);
        } catch (other) {
          if (!(other instanceof SyntaxError || other instanceof RangeError)) throw other;
        }
      }
      throw error;
    }
  }
  function readNotation(input, context) {
    if (typeof input !== "string") return fromFormula(input, context);
    try {
      return parseLiteral(input);
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError)) throw e;
    }
    return fromFormula(parse(input), context);
  }
  function readInput(input, asValue) {
    let value;
    if (typeof input === "string") try {
      const reading = {};
      value = readValue(input, reading);
      if (reading.term) return asValue ? value : reading.term;
      const t = fromParameters(value);
      if (!compare3(parameters(t), value)) return asValue ? value : t;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
    }
    if (!asValue) return readNotation(input, {});
    try {
      return parameters(readNotation(input, {}));
    } catch (e) {
      if (value && (e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) return value;
      throw e;
    }
  }
  var readClosed = (input) => withSourceSize(readInput(input, false), typeof input === "string" ? input.length : 0);
  var compareProjection = (a, b) => compare3(readInput(a, true), readInput(b, true));
  var spellings = /* @__PURE__ */ new WeakMap();
  function finalReadings(term) {
    if (isTop(term) || isZero(term)) return [];
    const root2 = unit(terms(term).at(-1));
    if (root2.kind !== "projected" || isZero(root2.argument)) return [];
    const first4 = unit(terms(root2.argument)[0]);
    if (first4.kind !== "projected" || !same(first4.subscript, alpha) || isZero(first4.argument)) return [];
    const inner = unit(terms(first4.argument)[0]);
    if (comparePoints(name(inner), alpha) <= 0) return [];
    let t = root2;
    while (t.kind === "projected" && !isZero(t.argument)) {
      const parts2 = terms(t.argument);
      t = unit(parts2.at(-1));
    }
    if (t.subscript?.level !== 2) return [];
    const readings = [];
    if (same(t.subscript, alpha)) readings.push({ expose: true });
    readings.push({ raised: true });
    return readings;
  }
  function exposedSpelling(term, context, expected) {
    const value = compact2(term, context);
    if (!context.changed) return;
    const candidate = printFactors(value);
    if (!compare3(readValue(candidate), expected)) return candidate;
  }
  var second3 = after(alpha, 2);
  function opensSecond2(term) {
    const todo = [term];
    while (todo.length) {
      for (const part of terms(todo.pop())) {
        const x = unit(part);
        if (x.kind !== "projected" || isZero(x.argument)) continue;
        if (same(x.subscript, alpha) && same(name(unit(terms(x.argument)[0])), second3))
          return true;
        todo.push(x.argument);
      }
    }
    return false;
  }
  function checked(expected, build) {
    try {
      const text = build();
      if (text && !compare3(readValue(text), expected)) return text;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError)) throw e;
    }
  }
  function candidateText(term, expected) {
    if (term.kind === "sum" || term.kind === "multiple") {
      const text2 = checked(expected, () => terms(term).map((t) => t.kind === "multiple" ? print2(t.unit) + "·" + t.value : print2(t)).join("+"));
      if (text2) return text2;
    }
    const lift2 = liftedContext(term);
    if (lift2) {
      const { stem, index: index2, follow, copies } = lift2;
      if (follow && !higherBranch(term)) {
        const whole = checked(expected, () => print(compact2(term)));
        if (whole) return whole;
      }
      const lifted = checked(expected, () => {
        const x = writeLifted(parseBound(print2(stem)), index2, follow && parseBound(print2(follow)), copies);
        return x && print(x);
      }) ?? checked(expected, () => {
        if (index2 && !higherBranch(term)) return print(compact2(term));
      }) ?? checked(expected, () => {
        if (!index2) return;
        const value = parameters(stem), slot = liftedLeaf(value);
        return slot && explicit(value, slot, point(1, index2));
      });
      if (lifted) return lifted;
    }
    if (term.kind === "projected" && atStart(term.subscript) && (term.argument.kind === "sum" || term.argument.kind === "multiple")) {
      const joined = checked(expected, () => {
        const first4 = unit(terms(term.argument)[0]);
        if (first4.kind !== "projected" || !same(first4.subscript, alpha) || isZero(first4.argument) || comparePoints(
          name(unit(terms(first4.argument)[0])),
          alpha
        ) <= 0) return;
        const xs = terms(term.argument);
        let k = xs.length;
        while (k && comparePoints(name(unit(xs[k - 1])), alpha) < 0) k--;
        const grouped = k > 1 && k < xs.length ? [join(xs.slice(0, k)), ...xs.slice(k)] : xs;
        const parts2 = grouped.map((t) => {
          const inner = parseBound(print2(apply(Omega, unit(t))));
          const a = inner.kind === "projection" && same(inner.subscript, Omega) ? inner.argument : log(inner);
          return multiple(a, coefficient(t));
        });
        return printFactors({ kind: "projection", subscript: Omega, argument: join(parts2) });
      });
      if (joined) return joined;
    }
    const opened = checked(expected, () => {
      const x = writeReturn(term, (u) => parseBound(print2(u)));
      return x && printFactors(x);
    });
    if (opened) return opened;
    const readings = finalReadings(term);
    let text;
    if (opensSecond2(term)) try {
      const context = { relative: true };
      const spelling = compact2(term, context);
      const candidate = readings.length ? printFactors(spelling) : print(spelling);
      if (context.changed && !compare3(readValue(candidate), expected)) text = candidate;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError)) throw e;
    }
    if (!text) for (const context of readings) {
      let candidate;
      try {
        candidate = exposedSpelling(term, context, expected);
      } catch (e) {
        if (!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError)) throw e;
      }
      if (!candidate) continue;
      if (!context.returns) {
        text = candidate;
        break;
      }
      text ??= candidate;
    }
    if (!text) try {
      const spelling = compact2(term);
      if (spelling.kind === "projection" && spelling.argument.kind === "indexed" && spelling.argument.name === "OFP") {
        const folded = checked(expected, () => printFactors({
          ...spelling,
          argument: indexed("I", spelling.argument.index)
        }));
        if (folded) return folded;
      }
      const candidate = readings.length ? printFactors(spelling) : print(spelling);
      if (!compare3(readValue(candidate), expected)) text = candidate;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError)) throw e;
    }
    return text;
  }
  function print2(term) {
    if (!isClosed(term)) return print(term);
    if (spellings.has(term)) return spellings.get(term);
    const value = parameters(term);
    let text = candidateText(term, value);
    if (!text) {
      text = explicit(value);
      if (compare3(readValue(text), value))
        throw new Error("写全投影后参数发生改变，无法还原 " + text);
    }
    spellings.set(term, text);
    return text;
  }
  function fundamental3(x, n, variant = "normal") {
    if (!isClosed(x)) return fundamental(x, n, variant);
    const child2 = fundamental2(x, n, variant);
    const copies = n < 4294967295 && isLimit2(x) ? n + 1 : 0;
    return withSourceSize(child2, sourceSize(x) + copies);
  }

  // ../src/Version.mjs
  var version = "4.4.4";

  // Translator.mjs
  function compare4(a, b) {
    return compare2(typeof a === "string" ? readClosed(a) : a, typeof b === "string" ? readClosed(b) : b);
  }
  function reconstruct(term) {
    return columnsOf(readClosed(term));
  }
  function mismatch(a, b) {
    const common = Math.min(a.length, b.length);
    let i = 0;
    while (i < common && a[i].length === b[i].length && a[i].every((v, j) => b[i][j] === v)) i++;
    return i === a.length && i === b.length ? 0 : i + 1;
  }
  function checkedMatrix(input) {
    const a = parseMatrix(input), term = fromColumns(a), text = print2(term);
    const round = readClosed(text);
    if (compare4(term, round) !== 0) throw new Error("投影式显示后读回的值已改变，未通过校验");
    const index2 = mismatch(a, columnsOf(round));
    if (index2) throw new Error("第 " + index2 + " 列未通过往返校验，候选投影式 " + text);
    return { a, term };
  }
  function checkedProjection(input) {
    if (typeof input !== "string" && typeof input?.kind !== "string")
      throw new TypeError("需要投影式文本或投影项");
    const term = readClosed(input), a = columnsOf(term);
    if (compare4(fromColumns(a), term) !== 0) throw new Error("候选矩阵 " + printMatrix(a) + " 回译后与输入不符");
    return { a, term: withSourceSize(term, a.length) };
  }
  function toProjection(input) {
    return print2(checkedMatrix(input).term);
  }
  function toColumns(input) {
    return checkedProjection(input).a;
  }
  function toBMS(input, style = "simple") {
    return printMatrix(toColumns(input), style);
  }
  function translate(input, from) {
    if (from !== "bms" && from !== "projection") throw new TypeError("输入方向应为 bms 或 projection");
    const { a, term } = from === "bms" ? checkedMatrix(input) : checkedProjection(input);
    return { bms: printMatrix(a), matrix: printMatrix(a, "matrix"), projection: print2(term), columns: a.length };
  }
  return __toCommonJS(Translator_exports);
})();
if(typeof module==='object'&&module.exports)module.exports=BMSProjection;
