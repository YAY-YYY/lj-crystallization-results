import LJ.Price9.Kernel
import LJ.Price9.Quintics
import LJ.Price9.Lines
import LJ.Smaller.Test

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem block96 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 68215231823600 672568911326928 (some 72298401096075) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨7178,102⟩
    [10, 10, 10, 10] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block97 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18171012091650 169039116147936 (some 18189162106775) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [10, 10, 10, 10] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block98 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 483931420225 4497367117344 (some 484560322444) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [10, 10, 10, 10] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block99 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7966765961 73942230936 (some 7998866450) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨5904,102⟩
    [10, 10, 10, 10] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block100 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 150323653775 1389605188692 (some 159001306800) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [10, 10, 10, 10] [hints0, hints0, hints0, hints0] [] (by decide +kernel)

theorem block101 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 604430681700 5282472379623 (some 605034413950) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [10, 10, 10, 11] [hints0, hints0, hints0, hints5] [] (by decide +kernel)

theorem block102 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 16097232050 140542722417 (some 16118151512) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6002,102⟩
    [10, 10, 11, 11] [hints0, hints0, hints5, hints5] [] (by decide +kernel)

theorem block103 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 128261054152 1118376242907 (some 128777856400) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6296,102⟩
    [10, 11, 11, 11] [hints0, hints5, hints5, hints5] [] (by decide +kernel)

theorem block104 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 77444404985600 672568911326928 (some 81760282140075) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨7178,102⟩
    [11, 11, 11, 11] [hints5, hints5, hints5, hints5] [] (by decide +kernel)

theorem block105 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 20549100019650 169039116147936 (some 20569625374775) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6982,102⟩
    [11, 11, 11, 11] [hints5, hints5, hints5, hints6] [] (by decide +kernel)

theorem block106 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 547264792225 4497367117344 (some 547976000524) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6492,102⟩
    [11, 11, 11, 11] [hints5, hints5, hints6, hints6] [] (by decide +kernel)

theorem block107 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1090137095201 8947009943256 (some 1094529584450) :=
  Smaller.panel_sound normalized unit_scale prepared h checked_rows ⟨6590,102⟩
    [11, 11, 11, 11] [hints5, hints6, hints6, hints6] [] (by decide +kernel)

end LJ.Price9
