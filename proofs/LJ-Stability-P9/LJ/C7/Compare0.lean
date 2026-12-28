import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK0 : ang.qRow 0 = true := by decide +kernel
theorem rowOK1 : ang.qRow 1 = true := by decide +kernel
theorem rowOK2 : ang.qRow 2 = true := by decide +kernel
theorem rowOK3 : ang.qRow 3 = true := by decide +kernel
theorem rowOK4 : ang.qRow 4 = true := by decide +kernel
theorem rowOK5 : ang.qRow 5 = true := by decide +kernel
theorem rowOK6 : ang.qRow 6 = true := by decide +kernel
end LJ.C7
