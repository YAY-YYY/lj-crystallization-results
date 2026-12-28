import LJ.Q.Transform
import LJ.C7.Angles

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem rowOK21 : ang.qRow 21 = true := by decide +kernel
theorem rowOK22 : ang.qRow 22 = true := by decide +kernel
theorem rowOK23 : ang.qRow 23 = true := by decide +kernel
theorem rowOK24 : ang.qRow 24 = true := by decide +kernel
theorem rowOK25 : ang.qRow 25 = true := by decide +kernel
theorem rowOK26 : ang.qRow 26 = true := by decide +kernel
theorem rowOK27 : ang.qRow 27 = true := by decide +kernel
end LJ.C7
