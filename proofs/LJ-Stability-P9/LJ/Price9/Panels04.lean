import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block48 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 8204793477 115800432391 (some 8410703364) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5904,102⟩
    [4, 4, 4, 4] [hints0, hints0, hints0, hints0] [8365660576, 8384964628] (by decide +kernel)

theorem block49 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 127890449964 1760824126541 (some 128018192634) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [4, 4, 4, 5] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block50 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 85149642150 1171189353475 (some 85260299976) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [4, 4, 5, 5] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block51 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 678463404696 9319802024225 (some 681197137200) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [4, 5, 5, 5] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block52 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4096582164288 56047409277244 (some 4163438785121) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [5, 5, 5, 5] [hints0, hints0, hints0, hints0] [4109117780694, 4113296319496] (by decide +kernel)

theorem block53 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3139235253906 42259779036984 (some 3142370861711) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [5, 5, 5, 5] [hints0, hints0, hints0, hints3] [] (by decide +kernel)

theorem block54 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2090107264225 28108544483400 (some 2092823502604) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6688,102⟩
    [5, 5, 5, 5] [hints0, hints0, hints3, hints3] [] (by decide +kernel)

theorem block55 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4163438785121 55918812145350 (some 4180214528450) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [5, 5, 5, 5] [hints0, hints3, hints3, hints3] [] (by decide +kernel)

theorem block56 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3142370861711 42035556957933 (some 3192854883603) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [5, 5, 5, 5] [hints3, hints3, hints3, hints3] [] (by decide +kernel)

theorem block57 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 802471476786 10564944759246 (some 803273020991) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [5, 5, 5, 6] [hints3, hints3, hints3, hints4] [] (by decide +kernel)

theorem block58 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 534286642225 7027136120850 (some 534980984524) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [5, 5, 6, 6] [hints3, hints3, hints4, hints4] [] (by decide +kernel)

theorem block59 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 304081417486 3994200867525 (some 305306652700) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6394,102⟩
    [5, 6, 6, 6] [hints3, hints4, hints4, hints4] [] (by decide +kernel)

end LJ.Price9
