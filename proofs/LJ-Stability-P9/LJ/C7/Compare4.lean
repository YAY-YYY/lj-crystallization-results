import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK28 : ang.qRow 28 = true := by decide +kernel
theorem rowOK29 : ang.qRow 29 = true := by decide +kernel
theorem rowOK30 : ang.qRow 30 = true := by decide +kernel
theorem rowOK31 : ang.qRow 31 = true := by decide +kernel
theorem rowOK32 : ang.qRow 32 = true := by decide +kernel
theorem rowOK33 : ang.qRow 33 = true := by decide +kernel
theorem rowOK34 : ang.qRow 34 = true := by decide +kernel
end LJ.C7
