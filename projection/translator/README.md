# BMS 与投影互译 v4.2.1

直接打开 [BMS_projection.html](BMS_projection.html)。在左侧输入，点击双向箭头可把结果送回输入框。可复制投影纯文本、LaTeX、BMS 简写或完整矩阵。页面自带计算代码，离线可用。导入 ne-rewritten 展开投影请用独立的 [Projection.import.js](../Projection.import.js)。

范围从空矩阵到 `0 1111`，包括两端。上界对应 `ψ(ω-P)`。对每一个合法输入，投影式以下的标准项与输入以下的标准矩阵保序一一对应。见[实际输出的逐点证明](../proof/转换正确性.md)和[三种基本列的同构证明](../proof/同构.md)。开式算术、化简的读法和展开例子见[投影说明](../README.md)。

4.2.1 将可合并的 ω 幂直接写成大序数的幂。4.2.0 的原式仍可输入，见[合并示例](../README.md#421-的幂)。

4.2.0 区分同层增加 Ω 下标、进入下一 α 点和返回原投影。部分 4.1.0 的短式现在指向其他矩阵，见[例子和迁移说明](../README.md#420-的下标和返回)。

4.1.0 区分同层升幂和进入 α₂ 后再次投影，保留 β₂ 的返回位置。I 只接受一个编号。保存过旧短式时，请按[新旧读法](../README.md#410-的闭项和重绑)转换。

4.0.0 修订了 `XY1` 的首个右因子、升到更高投影点后的起点及嵌套返回。旧版保存的部分简写需要按 [迁移说明](../README.md#400-的下标与返回) 转换。

## 输入

* BMS 接受空格简写、括号列、按列组成的二维数组或其 JSON 文本。例如 `0 111 22`、`(0)(1,1,1)(2,2)` 和 `[[],[1,1,1],[2,2]]` 等价。列尾的零省略。简写中同一列的多位数用括号分开，例如 `(10)(10)(10)`。空矩阵 `∅` 对应投影式 `0`，单列 `0` 对应 `1`。
* 投影可用 `ψ(ψ_α(α₂))`、`ψ(ψ_{α}(α_{2}))` 等写法。解析时保留实际投影下标和作用域。若某个化简式无法读回原项，结果会写全相应投影。
* 互译时检查列的父项、标准性与反向还原。错误信息给出已知的出错列或公式位置。有限右系数可直接在投影里保存。输出矩阵时每个出现位置各占一列，实际所需的列数受 JS 数组长度和可用内存限制。

例如 `0 111 211 31 211 31 2` 默认写成 `ψ(ψ_{α}(D·α^{2}))`，输入 `ψ(ψ_I(I²))` 也能回到同一项。这两种写法在同一套作用域规则下读入。见[回指与不动点](../README.md#两次回到同一层时怎样读)。

## 以 `X11` 或 `XY1` 结尾的例子

| BMS | 默认投影式 |
|---|---|
| `0 111 211` | `ψ(Ω_{ω²})` |
| `0 111 211 311` | `ψ(I_ω)` |
| `0 111 22 211 311` | `ψ(ψ_α(α₂·D·ω))` |
| `0 111 221` | `ψ(ψ_α(Ω_{α+2}·ω))` |
| `0 111 221 2` | `ψ(ψ_α(Ω_{α+2}·ω+1))` |
| `0 111 221 211` | `ψ(ψ_α(Ω_{α+2}·ω²))` |
| `0 111 221 211 311` | `ψ(ψ_α(Ω_{α+2}·D·ω))` |
| `0 111 221 211 311 411 511` | `ψ(ψ_α(Ω_{α+2}·D^{D^{D^{D}}}·ω))` |
| `0 111 221 211 321` | `ψ(ψ_α(Ω_{α+2}²·ω))` |
| `0 111 221 221` | `ψ(ψ_α(Ω_{α+3}·ω))` |
| `0 111 221 3` | `ψ(ψ_α(Ω_{α+ω}))` |
| `0 111 221 311` | `ψ(ψ_α(Ω_D·ω))` |
| `0 111 221 321` | `ψ(ψ_α(I_{α+1}·ω))` |
| `0 111 221 321 421` | `ψ(ψ_α(M_{α+1}·ω))` |
| `0 111 22 21 111` | `ψ(ψ_α(α₂+Ω_ω))` |
| `0 111 221 21 111` | `ψ(ψ_α(Ω_{α+2}·ω+Ω_ω))` |
| `0 111 222 21 111` | `ψ(ψ_α(α_ω+Ω_ω))` |
| `0 111 222 211` | `ψ(ψ_α(α_ω+ψ_{α₂}(α_ω)·ω))` |
| `0 111 222 211 321 311` | `ψ(ψ_α(α_ω+ψ_{α₂}(α_ω+Ω_{α+2}·D)·ω))` |

这里 `D=Ω_{α+1}`。程序按投影的作用域决定右因子的位置。输入 `ψ(ψ_α(Ω_{α+2}+ψ_α(D^{D^{D}}·ω)))` 或 `ψ(ψ_α(Ω_{α+2}+D^{D^{D}}·ω))` 都回到 `0 111 221 211 311 411 511`。`0 111 221` 在 `ψ_{α₂}` 的参数末尾加一，`0 111 221 211` 再加一，`0 111 221 3` 在这个投影的参数内把 `Ω_{α₂+1}` 右乘 `ω`。

## 命令行

从此目录运行 `node cli.mjs --version` 查看版本。下面两条命令的结果分别为 `ψ(ψ_{α}(Ω_{α+2}·ω))` 和 `0 111 221`。

```powershell
node cli.mjs bms "0 111 221"
node cli.mjs projection "ψ(ψ_α(Ω_{α+2}·ω))"
```

## JavaScript

浏览器载入 [BMS_projection.js](BMS_projection.js) 后使用全局对象 `BMSProjection`。同一文件可以用 Node 的 `require` 载入。ES 模块入口是 [Translator.mjs](Translator.mjs)。

```js
const P = require('./BMS_projection.js');
const x = P.fromBMS('0 111 221');
const y = P.fundamental(x, 1);
console.log(P.print(y));
console.log(P.toBMS(y));           // 0 111 22 331
console.log(P.compare(y, x));      // -1
console.log(P.toBMS('ψ(ω-P)'));    // 0 1111
const a = P.toProjection('0 111 221 211 311');
const b = P.toProjection('0 111 221 211 321');
console.log(P.compareProjection(a, b)); // -1
```

| 函数 | 输入与返回 |
|---|---|
| `version` | 版本字符串，与展开器和离线页共用 |
| `toProjection(bms)` | 读回并校验投影参数、闭项与原始列后的投影纯文本 |
| `compareProjection(a, b)` | 按点名、投影参数和指数比较两条投影文本，小于、等于、大于分别返回 `-1`、`0`、`1`。无需还原矩阵 |
| `toColumns(input)`、`toBMS(input, style)` | 从投影文本或项得到二维数组或 BMS 字符串。`style` 可选 `simple`（默认）或 `matrix` |
| `translate(input, from)` | `from` 取 `bms` 或 `projection`，返回 `{bms, matrix, projection, columns}`。末项是列数 |
| `parseMatrix(input)`、`printMatrix(columns, style)` | 读写列，规范化列尾的零 |
| `fromBMS(bms)`、`readClosed(input)`、`print(term)` | 从矩阵或投影读入项，或把项写为投影式。单独读入投影时不检查矩阵标准性 |
| `compare(a, b)`、`isLimit(term)`、`fundamental(term, n, mode)` | 对投影项比较、判极限、取基本列。下标从 0 开始，模式取 `normal`（默认）、`alter`、`short`，最后一种对应 `lnz-1` |
| `evaluate(tree)`、`reconstruct(term)` | 从已解码的三行树构造投影项，或由闭投影恢复列。用于独立核对 |

## 复核

从 `projection/` 目录运行。`full` 核对 ne-rewritten 实际 BM4 的三个模式、标准项顺序和文字读写。`normal` 使用独立的三行展开验证普通列。`legacy` 复现旧比较的分歧，并对每对逆序检查新输出。`spellings` 统计与旧显示不同的项，核对新版文本的读回和严格次序。`-Ordinal` 需要[配置 Mathlib](../README.md#构建和验证)，检验原始 BMS 到闭投影的逐项序型等式。`-CompareColumns 7` 让 Lean 从原始矩阵独立计算并核对七列以内的整棵参数树。旧试译模块 `Levels.mjs` 和 `Rules.mjs` 只由测试载入。

```powershell
node translator/build.mjs
node translator/check-translation.mjs 7 full
node translator/check-translation.mjs 8 normal
node translator/check-translation.mjs 8 legacy
node translator/check-translation.mjs 7 spellings
& ./proof/Check.ps1 -Ordinal -CompareColumns 7
```
