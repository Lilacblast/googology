// BMS 与投影互译 v3.0.0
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
    fundamental: () => fundamental,
    isLimit: () => isLimit,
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
  function scan(length, relation, visit) {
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
  function check(t) {
    const events = [];
    const result = scan(t.length, (x, j) => cmp(x, t[j]), (i, h, n) => events.push([i, h, n]));
    if (result.ok) return { ok: true, events };
    return { ...result, goal: t[result.column - 1].level, events };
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
    const r = check(tree);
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
  var stronger = (x, y) => !x ? y : !y || compareRanks(x, y) >= 0 ? x : y;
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
        } else stack.push(key.body);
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
      const previous = stack.length;
      if (visible && !inherit2) {
        if (relevant(key.body) && !memo.has(key.body)) stack.push(key.body);
        if (key.rest && !memo.has(key.rest)) stack.push(key.rest);
      }
      if (relevant(node.lower) && !memo.has(node.lower)) stack.push(node.lower);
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
          max = stronger(memo.get(key.body), memo.get(key.rest));
          if (sameRange) max = { body: key.body, position: key.position, rest: key.rest, upper: max };
        }
      } else if (key && key !== minimalTicket) omit(key);
      if (node.args) for (const arg of node.args) max = stronger(max, memo.get(arg));
      memo.set(node, stronger(max, memo.get(node.lower)));
      stack.pop();
    }
    result.upper = memo.get(body2);
    result.excluded = excluded;
    return result;
  }
  function collapse(body2, limit, rest2, scope2, band) {
    if (!limit) return { body: body2, upper: body2.support };
    const label = rawRank(scope2);
    const above = compareRanks(body2, normalRank(advancePoint(scope2))) >= 0;
    const retained = rest2 && makeFrame(rest2, label, band, above, void 0, true);
    const step = makeFrame(body2, label, band, above, retained);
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
    while (a.tag === 2 && b.tag === 2) {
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
  function compareRanks(a, b) {
    const known = knownOrder(a, b);
    if (known !== void 0) return known;
    const compared = /* @__PURE__ */ new Map(), stack = [];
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
        if (!memo) compared.set(job.a, memo = /* @__PURE__ */ new Map());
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
      case "power": {
        const powers2 = [];
        let current = x;
        while (current.kind === "power" && !ranks.has(current)) {
          powers2.push(current);
          current = current.exponent;
        }
        result = normalRank(current);
        while (powers2.length) {
          result = rankNode(2, [result]);
          ranks.set(powers2.pop(), result);
        }
        break;
      }
      case "point":
        result = rankNode(pointTag(x.level), [normalRank(x.index)]);
        break;
      case "indexed": {
        const args = [];
        if (x.parameters) args.push(normalRank(x.parameters.place ?? natural(x.parameters.middle.length + 1)));
        args.push(normalRank(x.order));
        if (x.parameters) for (const t of x.parameters.middle) args.push(normalRank(t));
        args.push(normalRank(x.index));
        result = rankNode(4 + family(x), args);
        break;
      }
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
        return x.parameters || !isZero(x.order) ? 1.46 : 1.4;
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
  function indexed(name2, index2 = one, order = zero, parameters2) {
    if (!parameters2 && isZero(order) && isZero(index2)) return zero;
    if (name2 === "Π" && isOmega(index2)) return project(alpha, point(2, natural(2)));
    const out = { kind: "indexed", name: name2, index: index2, order };
    if (parameters2) out.parameters = parameters2;
    if (hasFamily(index2) && (family(index2) > family(out) || index2.kind === "indexed" && family(index2) === family(out) && compareOrder(index2, out) > 0) && compare(largestParameter(out), index2) < 0) return index2;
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
  function compareOrder(x, y) {
    if (!x.parameters && !y.parameters) return compare(x.order, y.order);
    const a = x.parameters, b = y.parameters;
    const left = a?.middle ?? [], right = b?.middle ?? [];
    const c = compare(a?.place ?? natural(left.length + 1), b?.place ?? natural(right.length + 1)) || compare(x.order, y.order) || sign(left.length, right.length);
    if (c) return c;
    for (let i = 0; i < left.length; i++) {
      const result = compare(left[i], right[i]);
      if (result) return result;
    }
    return 0;
  }
  function largestParameter(x) {
    let top = x.order;
    if (x.parameters) {
      for (const p of [x.parameters.place, ...x.parameters.middle]) if (p && compare(p, top) > 0) top = p;
    }
    return top;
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
      const relative2 = compare(comparisonArgument(u), secondBoundary(next2));
      if (relative2 === 0 && u === a.argument) position2 = 1;
      if (relative2 > 0 || relative2 === 0 && u !== a.argument) {
        position2 = 2;
        return a.subscript;
      }
      return { kind: "cut", point: a.subscript };
    });
    const ordinary2 = tag === 3 && (s.kind !== "point" || isOne(s.index) || !same(start, current));
    const step = collapse(normalRank(body2), limit, rest2, ordinary2 || change ? regular4 : s, tag);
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
    else if (x.kind === "indexed") out = rankNode(4 + family(x), [rawRank(x.order), rawRank(x.index)]);
    else out = normalRank(x);
    rawRanks.set(x, out);
    return out;
  }
  var firstInaccessible = (t) => named(t, "I") && !t.parameters && isZero(t.order) && isOne(t.index);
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
    const fixed = level === 1 ? "OFP" : "αfp";
    let name2 = fixed, step = times(edge3, s);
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
  function secondBoundary(s) {
    return point(s.level - 1, add(s, natural(2)));
  }
  function isSecondBoundary(s, t) {
    return s.kind === "point" && t.kind === "point" && t.level + 1 === s.level && isSuccessor(s.index) && t.index.kind === "sum" && same(t.index, add(s, natural(2)));
  }
  function advancePoint(s, n = 1) {
    return n ? point(s.level, add(s.index, natural(n))) : s;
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
  function diagonal2(n) {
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
  function isLimit(x) {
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
  function template(path, root2, source, point3) {
    const out = [{ point: point3, before: zero }];
    let scope2 = { point: path[root2].point, image: point3 };
    let next2 = source === root2 ? point3 : void 0;
    for (let i = root2 + 1; i < path.length; i++) {
      const t = path[i], before = rebind(t.before, scope2);
      if (i === path.length - 1) out.push({ before });
      else {
        scope2 = enter(scope2, t.point);
        if (!scope2) throw new Error("最右侧投影离开了应当重绑的作用域");
        if (i === source) next2 = scope2.image;
        out.push({ point: scope2.image, before });
      }
    }
    return { out, next: next2 };
  }
  function plug(t, inner) {
    return enclose(t, sum([t.at(-1).before, inner]), 0, t.length - 2);
  }
  function fundamental(x, n, variant = "normal") {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError("基本列下标须为非负安全整数");
    if (isTop(x)) return diagonal2(variant === "alter" ? n + 1 : n);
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
    const source = outside(path, i);
    if (source < 0) throw new RangeError("末项引用的投影点在作用域外");
    let root2 = source;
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
      const t = path.slice(source);
      t[0] = { point: t[0].point, before: zero };
      for (let j = 0; j < n; j++) value = plug(t, value);
    } else {
      const copies = [];
      let current = path[source].point;
      for (let j = 0; j < n; j++) {
        const t = template(path, root2, source, after(current, path[root2].point.level));
        copies.push(t.out);
        current = t.next;
      }
      if (extra) value = apply(after(current, path[root2].point.level));
      while (copies.length) value = plug(copies.pop(), value);
    }
    return plug(path, value);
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
    return join(out);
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
      let source = layer.outer;
      while (source && comparePoints(source.point, point3) >= 0) source = source.outer;
      const height = source ? source.height + 1 : 0;
      if (source ? comparePoints(after(source.point, point3.level), point3) !== 0 : !atStart(point3))
        throw new SyntaxError("第 " + (result.length + 1) + " 次投影的下标不在作用域内");
      const col = [layer.depth];
      if (height || point3.level > 1) col.push(height);
      if (point3.level > 1) col.push(point3.level - 1);
      if (col.length === 1 && !layer.depth) col.pop();
      result.push(col);
      const args = terms(body(call3));
      if (args.length) jobs.push({ args, at: 0, depth: layer.depth + 1, outer: { point: point3, height, outer: source } });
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
    const ready = operations && !/[,@]/.test(s) ? /* @__PURE__ */ new Map() : void 0;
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
        if (name2 === "I" && (s[i] === "," || s[i] === "@")) {
          const place = accept("@") ? sum3() : void 0;
          const middle = [];
          while (accept(",")) middle.push(sum3());
          need(")");
          const last2 = middle.pop() ?? zero;
          return indexed(name2, last2, index2, place || middle.length ? { place, middle } : void 0);
        }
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
      while (accept("·") || i < s.length && "ψΩαβγδωDΠIOM".includes(s[i])) x = productOf(x, exponent2());
      return x;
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
        const { base: base2, sub: sub2 } = shells.pop();
        need(base2 ? "}" : ")");
        result2 = base2 ? raise(base2, result2) : collapse3(sub2, result2);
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
        const { name: name2 } = x;
        if (name2 === "I" && x.parameters) {
          const { place, middle } = x.parameters;
          const out = ["I(", x.order];
          if (place) out.push("@", "(", place, ")");
          for (const t of middle) out.push(",", t);
          if (!place || middle.length || !isZero(x.index)) out.push(",", x.index);
          out.push(")");
          return out;
        }
        if (name2 === "I" && !isZero(x.order))
          return [name2, "(", x.order, ",", x.index, ")"];
        if (isOne(x.index) && ["I", "M", "OFP", "IFP", "MFP", "αfp"].includes(name2)) return [name2];
        return [name2, "_{", x.index, "}"];
      }
      case "power": {
        if (isOmega(x)) return ["ω"];
        const base2 = baseOf(x);
        if (isOmega(base2)) return ["ω^{", x.exponent, "}"];
        const { quotient, rest: rest2 } = divide(x.exponent, base2);
        if (base2.kind === "projection" && isOne(quotient) && compare(rest2, base2.subscript) < 0) {
          const factor2 = separate && (isSuccessor(rest2) || same(base2.subscript, alpha) && principal(unit(rest2)));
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

  // ../src/Spelling.mjs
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
    let origin2 = parent;
    if (leaf?.level === 1)
      while (origin2 && comparePoints(origin2.point, leaf) >= 0) origin2 = origin2.scope;
    else origin2 = void 0;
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
      let scope2 = parent;
      while (scope2 && comparePoints(scope2.point, point3) >= 0) scope2 = scope2.scope;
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
      let scope2 = open2.at(-1);
      while (scope2 && comparePoints(scope2.point, point3) >= 0) scope2 = scope2.scope;
      const expected = scope2 ? after(scope2.point, point3.level) : Omega;
      if (comparePoints(point3, expected)) throw new SyntaxError("下标无法在当前作用域生成");
      open2.push({ point: point3, args: [], scope: scope2, copies });
    }
    while (open2.length) close2();
    return join(roots);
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
  function location(v, base2) {
    if (base2) return add(alpha, difference(base2, v));
    if (isZero(v)) return v;
    const x = at(v);
    return x.kind === "point" && x.level === 1 ? x.index : x;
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
    for (const x of nodes) {
      const next2 = nodes[x.i + 1];
      if (x.marker || !x.scope || !next2) continue;
      if (next2.scope === x.scope && next2.parent === x.scope && next2.marker) x.up = next2;
      else if (next2.depth > x.scope.depth + 1) {
        let y = x;
        while (y.parent !== x.scope) y = y.parent;
        if (y.marker && y.scope === x.scope) {
          x.up = y;
          let t = x;
          while (t.parent !== y) t = t.parent;
          if (t.marker) x.chain = true;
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
  function inIndex(t, point3, reading = false) {
    const boundary3 = boundary2(point3, 1);
    const rename = (v, from, to, left, right) => mapArithmetic(v, (x) => same(x, from) ? to : same(x, left) ? right : x);
    return mapArithmetic(t, (x) => {
      if (reading) {
        if (x.kind !== "projection" || !same(x.subscript, point3)) return x;
        const y = x.argument;
        if (y.kind !== "point" || y.level !== 1) return x;
        const i2 = rename(y.index, point3, alpha, boundary3, edge);
        return i2 === y.index ? x : point(1, i2);
      }
      if (x.kind !== "point" || x.level !== 1) return x;
      const i = x.index, head = terms(i)[0];
      if (!head || compare(head, alpha) < 0 || same(unit(head), edge)) return x;
      if (compare(difference(alpha, i), alpha) < 0) return x;
      const moved = rename(i, alpha, point3, edge, boundary3);
      if (moved === i) return x;
      return project(point3, point(1, moved));
    });
  }
  function lowForward(nodes) {
    structure(nodes);
    const repeat = (x, t, end) => !end || end.i >= x.end ? times(t, natural(x.copies)) : t;
    function marker(x, end) {
      if (!end && x.step) return x.step;
      if (end) {
        let y = end;
        for (let t = end; t && t !== x; t = t.parent) if (!t.marker) y = t;
        end = y;
        if (y.stop) return y.stop;
      }
      function decorate(y) {
        if (y === end) return edge;
        if (!y.marker) return repeat(y, value(y, end).x, end);
        const s2 = add(...y.kids.filter((k) => !end || k.i <= end.i).map(decorate));
        return repeat(y, omegaPower(add(edge, s2)), end);
      }
      let terms3 = [];
      for (const digit3 of x.kids) if (digit3.marker && (!end || digit3.i <= end.i)) {
        terms3.push(repeat(digit3, omegaPower(add(...digit3.kids.filter((j) => !end || j.i <= end.i).map(decorate))), end));
      }
      let s = add(...terms3);
      if (compare(s, edge) < 0) s = add(one, s);
      else if (!end) {
        let last2 = x.kids.findLast((t) => t.marker && t.kids.length);
        if (last2) {
          while (last2.marker && last2.kids.length) last2 = last2.kids.at(-1);
        }
        if ((!last2 || last2.marker) && compare(split(s, edge)[1], omega) < 0) s = successor(s);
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
    function value(x, end) {
      if (x.val && !end) return x.val;
      const v = index2(x);
      x.base = x.chain ? v : x.scope?.base;
      x.bound = x.chain ? after(x.scope?.bound ?? alpha, 2) : x.scope?.bound;
      const loc = location(v, x.base);
      const s = point(1, successor(loc));
      let a = zero;
      for (const k of x.kids) if (!k.skip && !(k.marker && x.marker) && (!end || k.i <= end.i)) {
        const y = value(k, end);
        if (compare(y.x, x.base ? point(1, loc) : at(v)) > 0 && compare(y.a, a) > 0) {
          const [h, l] = split(y.a, y.s);
          a = isZero(l) ? h : add(h, y.x);
          if (k.copies > 1n) a = add(a, times(y.x, natural(k.copies - 1n)));
        } else a = add(a, repeat(k, y.x, end));
      }
      if (x.chain && !isZero(a)) a = inIndex(a, x.bound);
      const r = { a, s, v, x: project(s, a) };
      if (!end) x.val = r;
      return r;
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
  function address(index2) {
    if (compare(index2, indexed("OFP")) < 0) return index2;
    const items = terms(index2);
    if (!items.length) return index2;
    const h = unit(items[0]);
    if (h.kind === "indexed" && !h.parameters && isZero(h.order)) {
      const fac = critical.find((r) => r.name === h.name)?.increment ?? (h.name === "I" ? edge : h.name === "OFP" ? alpha : h.name === "M" ? powerD : null);
      if (fac) {
        const idx = terms(h.index), top = idx[0];
        if (top?.kind === "indexed" && same(indexed(h.name, top), top)) {
          return add(address(top), times(fac, join(idx.slice(1))), join(items.slice(1)));
        }
        return add(times(fac, h.index), join(items.slice(1)));
      }
    }
    if (h.kind === "projection" && same(h.subscript, alpha) && compare(h.argument, edge) >= 0) {
      const { quotient, rest: rest2 } = divide(h.argument, edge);
      if (isZero(rest2)) return add(removeFixed(quotient), join(items.slice(1)));
      if (same(rest2, alpha) && !isZero(quotient)) return add(quotient, one, join(items.slice(1)));
    }
    return index2;
  }
  function understand(x) {
    const k = baseOf(x);
    if (isOmega(k)) return { v: zero, body: log(x) };
    if (same(k, alpha)) return { v: alpha, body: difference(k, log(x)) };
    let v, body2 = difference(k, log(x));
    if (k.kind === "projection" && k.subscript.kind === "point" && k.subscript.level === 1) {
      v = address(predecessor(k.subscript.index));
      body2 = add(k.argument, body2);
    } else if (k.kind === "point" && k.level === 1) v = address(k.index);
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
        if (t.index.kind === "sum") {
          heads.set(t, t.index.terms[0]);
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
      result.push(o);
      return o;
    }
    function lower2(a, x, cut2, closed2) {
      if (isZero(x)) return;
      const xs = terms(x);
      let carried = zero;
      for (let i = 0; i < xs.length; i++) {
        let k = xs[i], n = coefficient(k), t = unit(k);
        if (a.scope?.base && !closed2 && same(t, edge)) {
          write(a, successor(a.scope.base), zero, true, cut2(add(carried, edge)), n);
        } else if (compare(t, edge) >= 0) {
          lower2(
            emit(a, a.scope, 1, a.v, a.step, n),
            removeEdge(t),
            (y) => cut2(add(carried, omegaPower(add(edge, y)))),
            closed2 && i === xs.length - 1
          );
        } else {
          const { v, body: body2 } = understand(t), d = cut2(add(carried, edge));
          if (same(v, alpha)) {
            let root2 = a;
            while (root2.marker) root2 = root2.scope;
            write(a, add(root2.v, d), body2, true, d, n, true);
          } else {
            const q = a.scope, top = baseOf(t);
            let local = v;
            if (q && !q.base && compare(q.v, inaccessible) >= 0 && indexHead(top)?.name === "OFP") {
              const start = location(q.v);
              if (compare(top.index, start) > 0) local = add(q.v, difference(start, top.index));
            }
            write(a, local, body2, true, d, n);
          }
        }
        carried = add(carried, k);
      }
    }
    function removeEdge(t) {
      const e = difference(edge, log(t));
      if (compare(e, t) >= 0) throw new RangeError("不能在当前作用域内消去 D，指数仍是 " + print(e));
      return e;
    }
    function digits2(a) {
      let e = log(a.step), closed2 = false;
      const [high, rest2] = split(e, edge);
      if (!isZero(high) && !isZero(rest2) && compare(rest2, omega) < 0) {
        let tail2 = log(unit(terms(high).at(-1)));
        while (!isZero(tail2) && compare(unit(terms(tail2).at(-1)), edge) >= 0) {
          tail2 = removeEdge(unit(terms(tail2).at(-1)));
        }
        if (isZero(tail2)) {
          closed2 = true;
          e = predecessor(e);
        }
      } else e = difference(one, e);
      let prefix = zero;
      const last2 = terms(high).at(-1);
      for (let term of terms(e)) {
        const x = unit(term), n = coefficient(term);
        lower2(emit(a, a.scope, 1, a.v, a.step, n), log(x), (y) => omegaPower(add(prefix, omegaPower(y))), closed2 && term === last2);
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
      while (q && compare(q.v, v) >= 0) q = q.scope;
      if (!q) throw new RangeError("下标 " + print(v) + " 没有可引用的投影点");
      const delta = difference(q.v, v);
      let step = unit(terms(delta)[0]);
      if (!decorated && p.marker && compare(v, p.v) >= 0) {
        step = p.step;
        q = p.scope;
      }
      return { scope: q, step, v: add(q.v, step), marker: !isOne(step) && p === q };
    }
    function write(p, v, body2, decorated = false, cut2, copies = 1n, self2 = false) {
      const a = pick(p, v, decorated);
      const relay = !same(a.v, v);
      if (relay && !decorated) throw new RangeError("当前层只能还原到 " + print(a.v) + "，无法继续到 " + print(v));
      if (relay) {
        v = a.v;
        body2 = zero;
      }
      const o = emit(p, a.scope, a.marker, v, a.step, copies);
      o.bound = self2 ? after(a.scope?.bound ?? alpha, 2) : a.scope?.bound;
      if (self2) o.base = v;
      else if (p?.base && compare(v, p.base) >= 0) o.base = p.base;
      o.cut = cut2;
      o.relay = relay;
      if (o.marker) {
        digits2(o);
        o.hasBody = !isZero(body2);
      } else if (!isZero(v) && !isOne(a.step)) pending.push([o, result.length]);
      list(o, self2 ? inIndex(body2, o.bound, true) : body2);
    }
    function visibleBound({ v, scope: scope2 }) {
      return point(1, successor(location(v, scope2?.base)));
    }
    function list(parent, body2, from = 0) {
      if (isZero(body2)) return;
      const base2 = result.length;
      const xs = terms(body2);
      let nested = false;
      for (let i = from; i < xs.length; i++) {
        const t = unit(xs[i]), n = coefficient(xs[i]);
        let { v, body: inner } = understand(t);
        const top = baseOf(t);
        if (parent?.base && compare(v, alpha) >= 0) {
          v = add(parent.base, difference(alpha, v));
        } else if (parent && compare(parent.v, inaccessible) >= 0 && compare(top, at(parent.v)) > 0) {
          if (top.level === 1 && compare(top.index, location(parent.v)) > 0) {
            v = add(parent.v, difference(location(parent.v), top.index));
          } else if (top.kind === "indexed" && top.name === "I" && compare(top.index, location(parent.v)) > 0) {
            v = add(parent.v, times(edge, difference(location(parent.v), top.index)));
          }
          if (top.kind === "indexed" && top.name === "I" && same(v, add(parent.v, edge))) v = add(parent.v, top);
        }
        if (parent && !parent.base && compare(parent.v, edge) >= 0 && compare(v, parent.v) < 0 && compare(at(v), at(parent.v)) > 0) {
          v = add(parent.v, v);
        }
        if (parent && !parent.base) {
          const head = indexHead(top);
          if (head) nested = true;
          if (head?.name === "OFP") {
            const start = address(head);
            if (compare(parent.v, start) < 0 && compare(v, start) < 0) v = add(start, v);
          }
        }
        const a = pick(parent, v);
        if (compare(a.v, v) < 0) {
          const [h, rest2] = split(body2, visibleBound(a)), first4 = terms(rest2)[0];
          if (isZero(h)) throw new RangeError("无法提取 " + print(t) + " 在当前投影层的高项");
          if (!first4 || compare(unit(first4), project(visibleBound(a), h)) <= 0) write(parent, a.v, h);
          const next2 = xs.length - terms(rest2).length;
          if (next2 <= i) throw new RangeError("高项未包含当前项 " + print(t));
          i = next2 - 1;
        } else write(parent, v, inner, false, void 0, n);
      }
      if (!parent || parent.marker) return;
      let tail2;
      for (let i = base2; i < result.length; i++) {
        const col = result[i];
        if (col.marker || col.scope !== parent || col.parent === parent) continue;
        const inner = !col.relay && !isOne(col.step);
        if (inner && (!nested || !col.cut || !col.parent.marker || col.parent.scope !== parent || compare(col.step, at(col.cut)) >= 0)) continue;
        let root2 = col, y = result[i + 1];
        for (; ; ) {
          if (root2.copies > 1n && (!y || y.depth <= root2.depth)) y = root2;
          if (root2.parent === parent) break;
          root2 = root2.parent;
        }
        if (inner) {
          if (compare(col.step, root2.step) >= 0) continue;
          const head = indexHead(col.step);
          if ((!head || compare(address(head), parent.v) <= 0) && !(y?.depth > root2.depth)) continue;
        } else if (!col.relay && !(y?.marker && y.parent === parent) && !(root2.marker && y?.depth > root2.depth)) continue;
        const [h, rest2] = split(body2, visibleBound(col));
        if (isZero(h)) throw new RangeError("无法在 " + print(body2) + " 中恢复换层所需的高项");
        const across = col.relay && col.cut && compare(col.step, at(col.cut)) >= 0;
        if (!across) for (let x = col; x !== parent; x = x.parent) x.copies = 1n;
        result.length = across ? result.indexOf(root2) : i + 1;
        while (pending.length && pending.at(-1)[1] > result.length) pending.pop();
        const first4 = terms(rest2)[0];
        if (!first4 || compare(unit(first4), project(visibleBound(col), h)) <= 0) write(parent, col.v, h);
        tail2 = xs.length - terms(rest2).length;
        if (!nested || across || !result[i + 1]?.marker || result[i + 1].parent !== parent || compare(col.step, root2.step) >= 0) break;
      }
      if (tail2 !== void 0 && tail2 < xs.length) list(parent, body2, tail2);
    }
    list(void 0, value);
    while (pending.length) {
      const [x, k] = pending.pop();
      const y = result[k];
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
      const m = emit(x.scope, x.scope, 1, x.v, x.step);
      digits2(m);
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
  function lift(parent, current, t, seriesHead) {
    if (current.series && parent === current.owner && seriesHead && compare(t, current.sub) >= 0) {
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
    I: power(secondBoundary3, natural(2)),
    M: power(secondBoundary3, secondBoundary3)
  };
  function secondArgument(value) {
    const base2 = baseOf(value), tail2 = difference(base2, log(value));
    if (same(base2, alphaBoundary)) return tail2;
    if (base2.kind === "projection" && same(base2.subscript, secondAlpha))
      return add(base2.argument, tail2);
    const ordinary2 = base2.kind === "point" && base2.level === 1;
    const step = ordinary2 ? secondBoundary3 : base2.kind === "indexed" && !base2.parameters && isZero(base2.order) && secondUnits[base2.name];
    if (!step || compare(base2, alphaBoundary) <= 0) return;
    let start = ordinary2 ? alphaBoundary.index : alpha, prefix = zero;
    const first4 = baseOf(unit(terms(base2.index)[0]));
    if (!same(base2.index, first4) && first4.kind === "indexed" && (ordinary2 || base2.name === "I" && first4.name === "M")) {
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
    const initial2 = !inside && same(high, point3);
    const head = initial2 ? secondAlpha : project(secondAlpha, moveSelf(high, point3));
    const tail2 = mapArithmetic(low, (u) => u.kind === "projection" && same(u.subscript, point3) ? reopen(u.argument, point3, !initial2) : u);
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
      const nested = closeAgain(u, point3);
      return nested ? project(point3, nested) : u;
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
      const relative2 = context.relative && opens && same(label.point, alpha) && same(first4.point, secondAlpha);
      x.context = relative2 ? nextAlpha(label) : change ? virtual(label) : label;
      if (relative2) context.changed = true;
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
    else if (base2.kind === "indexed" && !base2.parameters && isZero(base2.order)) {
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
      let { label, body: body2, depth, count, role, inside, relative: relative2, outer } = work.pop();
      if (label && !inside) {
        out.push({ depth, point: actual(label), copies: count });
      }
      if (isZero(body2)) continue;
      if (relative2) {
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
  function explicit(value, slot, replacement) {
    const out = [], todo = [value];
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
        todo.push(")", x.argument);
      } else if (x.kind === "factor") {
        if (!isOne(x.base)) out.push(print(x.base), "·");
        if (isOne(x.exponent)) out.push("ω");
        else {
          out.push("ω^{");
          todo.push("}", x.exponent);
        }
      } else out.push(print(x));
    }
    return out.join("");
  }
  function invalid2() {
    throw new SyntaxError("此式需要先展开投影简写");
  }
  var literalOps = (leaf) => ({
    sum: (xs) => sum2(xs.map((x) => leaf(plain(x)))),
    project: (s, a) => call2(s, leaf(plain(a))),
    power: (b, e) => isOmega(b) ? power2(leaf(plain(e))) : invalid2(),
    times: (a, b) => {
      if (b.kind === "number") return multiple(unit(leaf(plain(a))), coefficient(a) * BigInt(b.value));
      if (a.kind !== "point") return invalid2();
      if (isOmega(b)) return factor(a, one);
      if (b.kind === "factor" && isOne(b.base)) return factor(a, b.exponent);
      return invalid2();
    }
  });
  var ops = literalOps((x) => x);
  function readExplicit(input, leaf) {
    return plain(parse(input, leaf ? literalOps(leaf) : ops));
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
      let scope2 = parent;
      while (scope2 && comparePoints(scope2.point, s) >= 0) scope2 = scope2.scope;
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
  function replaceIndex(x, replacement, read) {
    const trail = [];
    let v = x;
    while (true) {
      if (v.kind === "sum") {
        trail.push(v);
        v = v.terms.at(-1);
      } else if (v.kind === "power") {
        trail.push(v);
        v = v.exponent;
      } else if (v.kind === "projection") {
        trail.push(v);
        v = v.argument;
      } else if (v.kind === "point" && v.level === 1 || v.kind === "indexed") {
        if (read ? compare(v, Omega) > 0 && compare(v, D2) < 0 : same(v, Omega)) break;
        if (v.kind === "indexed") return;
        trail.push(v);
        v = v.index;
      } else return;
    }
    const original = v;
    v = replacement;
    while (trail.length) {
      const a = trail.pop();
      if (a.kind === "point") v = point(a.level, v);
      else if (a.kind === "power") v = omegaPower(v);
      else if (a.kind === "projection") v = project(a.subscript, v);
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
  function iterate(limit, n) {
    if (isOmega(n)) return limit;
    const index2 = Number(n.value) - 1;
    if (index2 > 4294967295) throw new RangeError("展开 Ω 下标所需的作用域数超过 JS 数组长度");
    return fundamental(limit, index2);
  }
  function readLifted(x, read) {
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
    return parameters(iterate(limit, index2));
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
    if (xs.length < 2 || coefficient(xs.at(-1)) !== 1n) return;
    const end = xs.at(-1);
    const n = repeated(end);
    if (!n && !point2(end, alpha)) return;
    const body2 = join(xs.slice(0, -1));
    if (!openEnd(body2)) return;
    return { stem: apply(Omega, body2), index: n, follow: n ? void 0 : apply(Omega, end) };
  }
  function writeLifted(original, index2, follow) {
    if (index2) return replaceIndex(original, point(1, index2), false)?.value;
    if (principal2(follow, Omega)) return replaceIndex(original, follow.argument, false)?.value;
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
  function readLiftedFull(text, writtenOut2) {
    let slot, index2;
    const v = readExplicit(text, (x) => {
      if (x.kind !== "point" || x.level !== 1 || !(isOmega(x.index) || x.index.kind === "number" && !isOne(x.index))) return x;
      if (slot) return x;
      index2 = x.index;
      return slot = call2(lower, zero);
    });
    if (slot && writtenOut2(v) && slot === liftedLeaf(v)) return liftedValue(v, index2);
    if (!slot) return v;
  }
  var root = (a) => apply(Omega, apply(alpha, a));
  var principal2 = (x, s) => x.kind === "projection" && same(x.subscript, s);
  var higher = (x) => x && name(unit(x)).level > alpha.level;
  var exposed = (x) => terms(body(x));
  var collapse2 = (s, a) => ({ kind: "projection", subscript: s, argument: a });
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
    while (!isZero(body(v))) v = last(body(v));
    return name(v).level === alpha.level;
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
  function writeReturn(term, render2) {
    if (!point2(term, Omega) || !point2(term.argument, alpha)) return;
    const xs = exposed(term.argument);
    let i = 0;
    while (higher(xs[i])) i++;
    if (!i || i === xs.length) return;
    const head = alphaBody(render2(root(join(xs.slice(0, i)))));
    if (!head) return;
    let j = i;
    while (j < xs.length && point2(unit(xs[j]), alpha)) j++;
    let value;
    if (i === j) {
      const n = repeated(xs[i], true);
      if (!n || isOmega(n) || i + 1 !== xs.length) return;
      value = multiple(collapse2(second2, head), BigInt(n.value) - 1n);
      j++;
    } else {
      const digits2 = join(xs.slice(i, j));
      const power3 = scalar(powers(digits2));
      const exponent2 = closesDigit(digits2) ? successor(power3) : power3;
      const tail2 = terms(exponent2).at(-1);
      const finite = tail2?.kind === "number" ? tail2 : zero;
      const high = isZero(finite) ? exponent2 : join(terms(exponent2).slice(0, -1));
      value = times(collapse2(second2, add(head, high)), omegaPower(finite));
    }
    const rest2 = scalar(parameters(join(xs.slice(j))));
    return collapse2(Omega, collapse2(alpha, add(head, value, rest2)));
  }
  function readReturn(x, read, readPowers, readRest) {
    const body2 = alphaBody(x);
    if (!body2) return;
    const a = terms(body2);
    for (let i = 1; i < a.length; i++) {
      const t = unit(a[i]), base2 = baseOf(t);
      if (!principal2(base2, second2)) continue;
      const head = join(a.slice(0, i));
      if (compare(head, point(2, omega)) < 0 || compare(base2.argument, head) < 0) continue;
      const original = fromParameters(read(project(Omega, project(alpha, head))));
      if (!point2(original, Omega) || !point2(original.argument, alpha)) continue;
      const prefix = original.argument.argument;
      if (!terms(prefix).every(higher)) continue;
      const e = add(difference(head, base2.argument), difference(base2, log(t)));
      if (isZero(e)) {
        if (i + 1 !== a.length) continue;
        const limit = root(sum([prefix, apply(alpha)]));
        return parameters(iterate(limit, natural(coefficient(a[i]) + 1n)));
      }
      if (coefficient(a[i]) !== 1n) continue;
      let digits2 = fromPowers(readPowers(e));
      if (closesDigit(digits2)) {
        if (!isSuccessor(e)) continue;
        digits2 = fromPowers(readPowers(predecessor(e)));
      }
      const outer = readRest(join(a.slice(i + 1)));
      const before = parameters(root(sum([prefix, digits2])));
      return call2(Omega, call2(alpha, sum2([before.argument.argument, outer])));
    }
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
  var third = point(2, natural(3));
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
  function indexTerm(x, weight) {
    if (compare(x, weight) >= 0) {
      const e = difference(weight, log(x));
      if (same(e, x)) {
        if (weight === self && same(x, point(1, add(alpha, omega))))
          return call2(second2, factor(edge2, one));
        if (weight === self && same(x, omegaAfterFirst)) return call2(x, x);
        if (weight === edge2 && same(x, third)) return call2(omegaAfterSecond, omegaAfterSecond);
        if (weight === edge2 && same(x, omegaAfterSecond)) return call2(third, boundary2(third, 1));
        return unsupported();
      }
      return factor(weight, terms2(e, (t) => indexTerm(t, weight)));
    }
    if (weight === edge2 && compare(x, second2) >= 0) return regular3(x);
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
  function raisedIndex(x, weight) {
    const b = baseOf(x);
    if (compare(b, weight) <= 0) return;
    if (weight === edge2) {
      const higher2 = risingIndex(b);
      if (higher2 && same(b, x)) return higher2;
    }
    if (weight === self && !same(b, x) && b.kind === "point" && b.level === 1) {
      const lead = indexTerm(b, weight);
      if (lead.kind === "projection")
        return call2(lead.subscript, sum2([lead.argument, terms2(rest(x, b), regular3)]));
    }
  }
  function series(t, weight) {
    if (compare(t, weight) < 0) return unsupported();
    return terms2(t, (x) => {
      if (compare(x, weight) >= 0)
        return factor(weight, raisedIndex(x, weight) ?? terms2(difference(weight, log(x)), (u) => indexTerm(u, weight)));
      if (weight === edge2 && compare(x, second2) >= 0) return regular3(x);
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
    } else if (same(b, third) || b.kind === "point" && b.level === 1 && compare(b, edge2) > 0) {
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
    return regular3(x);
  }
  function withReturns(x) {
    const opened = readReturn(
      x,
      ordinary,
      (e) => terms2(e, (t) => power2(readExponent(log(t)))),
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
  function diagonal3(x) {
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
  function readFull(text) {
    try {
      const v = readLiftedFull(text, writtenOut);
      if (!v) return;
      const d = diagonal3(v);
      if (d) return d;
      if (writtenOut(v)) return v;
    } catch (e) {
      if (!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError)) throw e;
    }
  }
  function readValue(text) {
    const full = readFull(text);
    if (full) return full;
    const x = parse(text);
    return x === upper ? x : terms2(x, principal3);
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
  function compactPrincipal(t, context) {
    const end = firstFamilies(t);
    if (end) return end;
    const first4 = unit(terms(t.argument)[0]);
    const inner = terms(body(first4))[0];
    const high = name(first4).level > 1 && inner && comparePoints(name(unit(inner)), name(first4)) > 0;
    const nodes = occurrences(t, !high, () => context.inputLength?.() ?? literal(t).length);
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
      value = readValue(input);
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
  var readClosed = (input) => readInput(input, false);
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
    const lift2 = liftedContext(term);
    if (lift2) {
      const { stem, index: index2, follow } = lift2;
      const lifted = checked(expected, () => {
        const x = writeLifted(parse(print2(stem)), index2, follow && parse(print2(follow)));
        return x && print(x);
      }) ?? checked(expected, () => {
        if (!index2) return;
        const value = parameters(stem), slot = liftedLeaf(value);
        return slot && explicit(value, slot, point(1, index2));
      });
      if (lifted) return lifted;
    }
    const opened = checked(expected, () => {
      const x = writeReturn(term, (u) => parse(print2(u)));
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

  // ../src/Version.mjs
  var version = "3.0.0";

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
    return { a, term };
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
