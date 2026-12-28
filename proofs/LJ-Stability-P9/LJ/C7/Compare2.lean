import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK14 : ang.qRow 14 = true := by decide +kernel
theorem rowOK15 : ang.qRow 15 = true := by decide +kernel
theorem rowOK16 : ang.qRow 16 = true := by decide +kernel
theorem rowOK17 : ang.qRow 17 = true := by decide +kernel
theorem rowOK18 : ang.qRow 18 = true := by decide +kernel
theorem rowOK19 : ang.qRow 19 = true := by decide +kernel
theorem rowOK20 : ang.qRow 20 = true := by decide +kernel
end LJ.C7
