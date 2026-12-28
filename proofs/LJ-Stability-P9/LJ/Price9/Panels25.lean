import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block300 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 45123518624375 42035556957933 (some 46663101870000) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints35, hints35, hints35, hints35] [] (by decide +kernel)

theorem block301 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5864000970000 5282472379623 (some 5869858195000) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6316,102⟩
    [24, 24, 24, 24] [hints35, hints35, hints35, hints36] [] (by decide +kernel)

theorem block302 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 156170405000 140542722417 (some 156373359200) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5846,102⟩
    [24, 24, 24, 24] [hints35, hints35, hints36, hints36] [] (by decide +kernel)

theorem block303 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1244349383200 1118376242907 (some 1249363240000) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints35, hints36, hints36, hints36] [] (by decide +kernel)

theorem block304 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 187835462240000 168142227831732 (some 194092974796875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [24, 24, 24, 24] [hints36, hints36, hints36, hints36] [] (by decide +kernel)

theorem block305 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 48782071781250 42259779036984 (some 48830797484375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints36, hints36, hints36, hints37] [] (by decide +kernel)

theorem block306 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 41908609375 36269089656 (some 41963072500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5658,102⟩
    [24, 24, 24, 24] [hints36, hints36, hints37, hints37] [] (by decide +kernel)

theorem block307 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 83480849375 72153305994 (some 83817218750) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5752,102⟩
    [24, 24, 24, 24] [hints36, hints37, hints37, hints37] [] (by decide +kernel)

theorem block308 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 48830797484375 42035556957933 (some 50419740091875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints37, hints37, hints37, hints37] [] (by decide +kernel)

theorem block309 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12672171071250 10564944759246 (some 12684828599375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6410,102⟩
    [24, 24, 24, 24] [hints37, hints37, hints37, hints0] [] (by decide +kernel)

theorem block310 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 337485975625 281085444834 (some 337924561900) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5940,102⟩
    [24, 24, 24, 24] [hints37, hints37, hints0, hints0] [] (by decide +kernel)

theorem block311 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1344526402450 1118376242907 (some 1349943902500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints37, hints0, hints0, hints0] [] (by decide +kernel)

end LJ.Price9
