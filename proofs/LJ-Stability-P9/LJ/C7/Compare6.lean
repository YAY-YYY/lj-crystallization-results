import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK42 : ang.qRow 42 = true := by decide +kernel
theorem rowOK43 : ang.qRow 43 = true := by decide +kernel
theorem rowOK44 : ang.qRow 44 = true := by decide +kernel
theorem rowOK45 : ang.qRow 45 = true := by decide +kernel
theorem rowOK46 : ang.qRow 46 = true := by decide +kernel
theorem rowOK47 : ang.qRow 47 = true := by decide +kernel
theorem rowOK48 : ang.qRow 48 = true := by decide +kernel
end LJ.C7
