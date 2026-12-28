import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block24 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9321038881751 168142227831732 (some 9738809103408) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [1, 1, 1, 1] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block25 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 305961154212 5282472379623 (some 306266761822) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [1, 1, 1, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block26 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6571269950 113340905175 (some 6579809768) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5904,102⟩
    [1, 1, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block27 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7479884104 128845189275 (some 7510022800) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5904,102⟩
    [1, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block28 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5600306501888 96081273046704 (some 5831002374549) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6884,102⟩
    [2, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block29 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10258684719666 169039116147936 (some 10268931550271) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [2, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block30 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6830246770225 112434177933600 (some 6839123146444) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6884,102⟩
    [2, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block31 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 13605672207281 223675248581400 (some 13660493540450) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [2, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block32 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10268931550271 168142227831732 (some 10680563566827) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [2, 2, 2, 2] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block33 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 894794567958 14086593012328 (some 895688328573) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [2, 2, 2, 3] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block34 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 595755486675 9369514827800 (some 596529711972) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [2, 2, 3, 3] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block35 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1186729285203 18639604048450 (some 1191510973350) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6688,102⟩
    [2, 3, 3, 3] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

end LJ.Price9
