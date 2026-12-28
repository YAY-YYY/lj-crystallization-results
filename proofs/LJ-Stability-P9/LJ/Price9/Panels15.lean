import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block180 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9789248689775 42035556957933 (some 10009946284800) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [20, 20, 20, 20] [hints15, hints15, hints15, hints15] [] (by decide +kernel)

theorem block181 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1257917548800 5282472379623 (some 1259174012800) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [20, 20, 20, 21] [hints15, hints15, hints15, hints16] [] (by decide +kernel)

theorem block182 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 33500931200 140542722417 (some 33544467968) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6002,102⟩
    [20, 20, 21, 21] [hints15, hints15, hints16, hints16] [] (by decide +kernel)

theorem block183 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2206048768 9242778867 (some 2214937600) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5610,102⟩
    [20, 21, 21, 21] [hints15, hints16, hints16, hints16] [] (by decide +kernel)

theorem block184 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 333004697600 1389605188692 (some 344199264675) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [21, 21, 21, 21] [hints16, hints16, hints16, hints16] [] (by decide +kernel)

theorem block185 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10467566606850 42259779036984 (some 10478022077975) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [21, 21, 21, 21] [hints16, hints16, hints16, hints0] [] (by decide +kernel)

theorem block186 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10478022077975 42259779036984 (some 10479830653200) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6786,102⟩
    [21, 21, 21, 21] [hints16, hints16, hints0, hints0] [] (by decide +kernel)

theorem block187 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1309978831650 5282472379623 (some 1311287296775) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [21, 21, 21, 21] [hints16, hints16, hints0, hints0] [] (by decide +kernel)

theorem block188 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 69774860450 281085444834 (some 69783777379) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6100,102⟩
    [21, 21, 21, 21] [hints16, hints16, hints0, hints0] [] (by decide +kernel)

theorem block189 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2577620 10382520 (some 2580640) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨4630,102⟩
    [21, 21, 21, 21] [hints16, hints0, hints0, hints0] [] (by decide +kernel)

theorem block190 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 277979379524 1118376242907 (some 278772825025) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [21, 21, 21, 21] [hints16, hints0, hints0, hints0] [] (by decide +kernel)

theorem block191 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3222025 12926067 (some 3225800) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨4630,102⟩
    [21, 21, 21, 21] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

end LJ.Price9
