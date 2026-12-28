import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block204 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 65950539720000 224189637108976 (some 69803454730625) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [23, 23, 23, 23] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block205 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 52631845271250 169039116147936 (some 52684416299375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [23, 23, 23, 23] [hints0, hints0, hints0, hints17] [] (by decide +kernel)

theorem block206 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1401694275625 4497367117344 (some 1403515873900) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [23, 23, 23, 23] [hints0, hints0, hints17, hints17] [] (by decide +kernel)

theorem block207 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 398876884175 1278144277608 (some 400484078750) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [23, 23, 23, 23] [hints0, hints17, hints17, hints17] [] (by decide +kernel)

theorem block208 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7526345185625 24020318261676 (some 7950685318125) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6688,102⟩
    [23, 23, 23, 23] [hints17, hints17, hints17, hints17] [] (by decide +kernel)

theorem block209 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 13987916441250 42259779036984 (some 14001888194375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [23, 23, 23, 24] [hints17, hints17, hints17, hints18] [] (by decide +kernel)

theorem block210 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 372526980625 1124341779336 (some 373011105100) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [23, 23, 24, 24] [hints17, hints17, hints18, hints18] [] (by decide +kernel)

theorem block211 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 742063963025 2236752485814 (some 745053961250) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6394,102⟩
    [23, 24, 24, 24] [hints17, hints18, hints18, hints18] [] (by decide +kernel)

theorem block212 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14001888194375 42035556957933 (some 14937686176875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints18, hints18, hints18, hints18] [] (by decide +kernel)

theorem block213 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3754341341250 10564944759246 (some 3758091344375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6410,102⟩
    [24, 24, 24, 24] [hints18, hints18, hints18, hints19] [] (by decide +kernel)

theorem block214 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 99985830625 281085444834 (some 100115769100) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5940,102⟩
    [24, 24, 24, 24] [hints18, hints18, hints19, hints19] [] (by decide +kernel)

theorem block215 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 398338298050 1118376242907 (some 399943322500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints18, hints19, hints19, hints19] [] (by decide +kernel)

end LJ.Price9
