import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK7 : ang.qRow 7 = true := by decide +kernel
theorem rowOK8 : ang.qRow 8 = true := by decide +kernel
theorem rowOK9 : ang.qRow 9 = true := by decide +kernel
theorem rowOK10 : ang.qRow 10 = true := by decide +kernel
theorem rowOK11 : ang.qRow 11 = true := by decide +kernel
theorem rowOK12 : ang.qRow 12 = true := by decide +kernel
theorem rowOK13 : ang.qRow 13 = true := by decide +kernel
end LJ.C7
