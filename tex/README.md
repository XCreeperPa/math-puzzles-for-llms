# 重建题册

在仓库根目录运行 `python problems/merge_problems.py` 更新合并版。安装 XeLaTeX 和 Python 的 pypdf 后，在仓库根目录打开 PowerShell，运行以下命令生成两本 PDF 并嵌入附录。

```powershell
Push-Location tex
foreach ($name in 'problems','answers') {
    xelatex -halt-on-error "$name.tex"
    xelatex -halt-on-error "$name.tex"
}
python package_pdf.py .
Pop-Location
```
