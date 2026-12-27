param([string]$Lean = (Join-Path $PSScriptRoot '../../../lean/lean-4.36.0-windows/bin/lean.exe'))
$ErrorActionPreference='Stop'
$former=$env:LEAN_PATH
Push-Location $PSScriptRoot
try {
 $shared=(Resolve-Path '../../P63/formal').Path
 Push-Location $shared
 try {
  $env:LEAN_PATH=$shared
  foreach($name in 'Compression','Dynamics','Counting'){
   & $Lean -o "$name.olean" "$name.lean"
   if($LASTEXITCODE -ne 0){ throw "$name failed" }
  }
 } finally { Pop-Location }
 $env:LEAN_PATH=$PSScriptRoot+';'+$shared
 foreach($name in 'Arm','Spider','Capacity','Decision','Moves','Plans','Normal','Sorting','Bridge','Columns','Frontier','Bands','Ranks','Summary65','Reserve','Fill','Restore','Books','Queue','Tickets','Online','States','Decode','Table','Factory','Reduced','Grading','CutOrder','Holes','Runs65','Frame65','Frames','SplitBlocks','Cap65','Route65','Untrace65','Sweep65','Budget65','Trial65','Chunks65','OneChunk65','Locate65','Lane65','Slot65','Window65','Assign65','GapCover65','OrderGap65','Tag65','Forward65','Undo65','Region65','Local65','Merge65','Join65','Tile65','Correct65','Cooling65','Probes65','Scan65','ScanAll65','Meter65','ClockRow65','ClockTable65','ClockKeys65','ClockSweep65','ClockMax65','Poly65','Input65','Words65','Examples'){
  & $Lean -o "$name.olean" "$name.lean"
  if($LASTEXITCODE -ne 0){ throw "$name failed" }
 }
} finally { Pop-Location; $env:LEAN_PATH=$former }

