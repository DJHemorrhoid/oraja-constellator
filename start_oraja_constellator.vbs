Option Explicit
Dim fs, script
Set fs = CreateObject("Scripting.FileSystemObject")
script = fs.BuildPath(fs.GetParentFolderName(WScript.ScriptFullName), "python\start_gui.vbs")
CreateObject("WScript.Shell").Run "wscript.exe " & Chr(34) & script & Chr(34), 0, False
