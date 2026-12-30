# Googology

大数数学的序数记号、展开工具与证明。每个项目放在单独的目录中。

## [投影](projection/)

范围从空矩阵至 `0 1111`，对应 `0` 至 `ψ(ω-P)`。

* [在线使用 BMS 与投影互译器](https://lilacblast.github.io/googology/projection/)
* [下载 ne-rewritten 投影展开器](https://raw.githubusercontent.com/Lilacblast/googology/main/projection/Projection.import.js)。保存为 JS 文件后导入自定义记号。
* [下载 BMS 与投影离线互译器](https://raw.githubusercontent.com/Lilacblast/googology/main/projection/translator/BMS_projection.html)。将文件保存为 HTML，用浏览器打开。
* [互译 API 与命令行](projection/translator/README.md) · [基本列与次序](projection/proof/同构.md) · [Lean 证明](projection/proof/OrderType.lean)

在仓库根目录运行 `node projection/translator/cli.mjs bms "0 111 221 211"` 即可试用。
