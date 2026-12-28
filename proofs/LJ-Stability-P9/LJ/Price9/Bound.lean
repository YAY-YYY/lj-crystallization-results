import LJ.Price9.Join
import LJ.C7.Complete
import LJ.C7.Gram
import LJ.Double.Transport

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem accepted :
    Q.Approved C7.ang (Double.budget C7.offers) where
  order := by decide +kernel
  basis := C7.angBasis
  matches_grid := C7.gram_sound
  boxes := Q.Complete.transport (C7.paid_all Double.relief) (V := Double.budget C7.offers) rfl
  positive := Edge.book_pos Double.relief C7.offers
  symm := Edge.book_symm Double.relief C7.offers

theorem certificate : Smaller.Witness axis (Double.budget C7.offers) (terms atoms) :=
  assemble accepted

theorem bound : Stability.B < 8.874620143434042 :=
  certificate.upper.trans_lt improved

end LJ.Price9
