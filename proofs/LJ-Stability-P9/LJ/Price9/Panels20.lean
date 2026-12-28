import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block240 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 87934052960000 168142227831732 (some 92494088176875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [24, 24, 24, 24] [hints23, hints23, hints23, hints23] [90214070568437] (by decide +kernel)

theorem block241 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 23246865341250 42259779036984 (some 23270085344375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints23, hints23, hints23, hints24] [] (by decide +kernel)

theorem block242 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 619111830625 1124341779336 (some 619916409100) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints23, hints23, hints24, hints24] [] (by decide +kernel)

theorem block243 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1233254509025 2236752485814 (some 1238223661250) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6222,102⟩
    [24, 24, 24, 24] [hints23, hints24, hints24, hints24] [] (by decide +kernel)

theorem block244 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 23270085344375 42035556957933 (some 24438345421875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints24, hints24, hints24, hints24] [] (by decide +kernel)

theorem block245 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6142175531250 10564944759246 (some 6148310609375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6410,102⟩
    [24, 24, 24, 24] [hints24, hints24, hints24, hints25] [] (by decide +kernel)

theorem block246 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 163578765625 281085444834 (some 163791347500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5940,102⟩
    [24, 24, 24, 24] [hints24, hints24, hints25, hints25] [] (by decide +kernel)

theorem block247 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5385861250 9242778867 (some 5407562500) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5470,102⟩
    [24, 24, 24, 24] [hints24, hints25, hints25, hints25] [] (by decide +kernel)

theorem block248 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 812999750000 1389605188692 (some 852546226875) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints25, hints25, hints25, hints25] [] (by decide +kernel)

theorem block249 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25927087391250 42259779036984 (some 25952984519375) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6598,102⟩
    [24, 24, 24, 24] [hints25, hints25, hints25, hints26] [] (by decide +kernel)

theorem block250 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 690491655625 1124341779336 (some 691388997100) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6128,102⟩
    [24, 24, 24, 24] [hints25, hints25, hints26, hints26] [] (by decide +kernel)

theorem block251 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1375441246025 2236752485814 (some 1380983311250) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6222,102⟩
    [24, 24, 24, 24] [hints25, hints26, hints26, hints26] [] (by decide +kernel)

end LJ.Price9
