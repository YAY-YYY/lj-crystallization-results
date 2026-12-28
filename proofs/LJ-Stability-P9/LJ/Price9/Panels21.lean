import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block252 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25952984519375 42035556957933 (some 27177055867500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints26, hints26, hints26, hints26] [] (by decide +kernel)

theorem block253 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 117767332500 182154219987 (some 117884963750) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5846,102⟩
    [24, 24, 24, 24] [hints26, hints26, hints26, hints27] [] (by decide +kernel)

theorem block254 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3136386250 4846300773 (some 3140462200) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5376,102⟩
    [24, 24, 24, 24] [hints26, hints26, hints27, hints27] [] (by decide +kernel)

theorem block255 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 724721489800 1118376242907 (some 727641610000) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints26, hints27, hints27, hints27] [] (by decide +kernel)

theorem block256 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 109397246360000 168142227831732 (some 114403771741875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [24, 24, 24, 24] [hints27, hints27, hints27, hints27] [] (by decide +kernel)

theorem block257 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 28753503371250 42259779036984 (some 28782223649375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints27, hints27, hints27, hints28] [] (by decide +kernel)

theorem block258 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 765764925625 1124341779336 (some 766760089900) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints27, hints27, hints28, hints28] [] (by decide +kernel)

theorem block259 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 217911946175 319536069402 (some 218789978750) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5940,102⟩
    [24, 24, 24, 24] [hints27, hints28, hints28, hints28] [] (by decide +kernel)

theorem block260 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4111746235625 6005079565419 (some 4294454938125) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6316,102⟩
    [24, 24, 24, 24] [hints28, hints28, hints28, hints28] [] (by decide +kernel)

theorem block261 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7555383521250 10564944759246 (some 7562930174375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6410,102⟩
    [24, 24, 24, 24] [hints28, hints28, hints28, hints0] [] (by decide +kernel)

theorem block262 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 201215400625 281085444834 (some 201476893900) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5940,102⟩
    [24, 24, 24, 24] [hints28, hints28, hints0, hints0] [] (by decide +kernel)

theorem block263 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 801631588450 1118376242907 (some 804861602500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints28, hints0, hints0, hints0] [] (by decide +kernel)

end LJ.Price9
