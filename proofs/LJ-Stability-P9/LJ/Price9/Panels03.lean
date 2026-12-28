import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block36 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14331013257168 224189637108976 (some 14762434560489) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [3, 3, 3, 3] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block37 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3710294734518 56346372049312 (some 3714000741933) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [3, 3, 3, 3] [hints0, hints0, hints0, hints1] [] (by decide +kernel)

theorem block38 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2470319472675 37478059311200 (some 2473529823012) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [3, 3, 3, 3] [hints0, hints0, hints1, hints1] [] (by decide +kernel)

theorem block39 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4920811520163 74558416193800 (some 4940638945350) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6884,102⟩
    [3, 3, 3, 3] [hints0, hints1, hints1, hints1] [] (by decide +kernel)

theorem block40 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3714000741933 56047409277244 (some 3823375505796) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [3, 3, 3, 3] [hints1, hints1, hints1, hints1] [] (by decide +kernel)

theorem block41 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 240235612038 3521648253082 (some 240475570053) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6394,102⟩
    [3, 3, 3, 4] [hints1, hints1, hints1, hints2] [] (by decide +kernel)

theorem block42 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 159949209675 2342378706950 (some 160157074692) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6394,102⟩
    [3, 3, 4, 4] [hints1, hints1, hints2, hints2] [] (by decide +kernel)

theorem block43 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 637229250966 9319802024225 (some 639796838700) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [3, 4, 4, 4] [hints1, hints2, hints2, hints2] [] (by decide +kernel)

theorem block44 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3847609120848 56047409277244 (some 3946108511961) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [4, 4, 4, 4] [hints2, hints2, hints2, hints2] [] (by decide +kernel)

theorem block45 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 34199633358 485744586632 (some 34233793473) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6100,102⟩
    [4, 4, 4, 4] [hints2, hints2, hints2, hints0] [] (by decide +kernel)

theorem block46 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22770164175 323086718200 (some 22799755572) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6100,102⟩
    [4, 4, 4, 4] [hints2, hints2, hints0, hints0] [] (by decide +kernel)

theorem block47 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10870822347 154046314450 (some 10914624150) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6002,102⟩
    [4, 4, 4, 4] [hints2, hints0, hints0, hints0] [] (by decide +kernel)

end LJ.Price9
