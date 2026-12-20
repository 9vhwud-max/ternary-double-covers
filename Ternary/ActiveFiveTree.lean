import Ternary.Basic

/-! A small triangular integer elimination for the eight-dimensional modular price. -/
namespace Ternary.Active.Modular

private def low (u v k : Nat) : Nat := (v+k-1-u)/k

set_option maxHeartbeats 3000000 in
private theorem tree :
    ∀ b' : Fin 11, ∀ c' : Fin 15,
    let b := b'.val; let c := c'.val
    let s := 10*b+3*c
    let w := 174237*c+71246*(s-72)
    72 ≤ s → w ≤ 2577078 →
    ∀ d' : Fin 3,
    let p := 14*b+8*c
    let d := low p 252 3 + d'.val
    let w := w+341775*(p+3*d-252)
    w ≤ 2577078 →
    ∀ e' : Fin 4,
    let q := 98*b+81*c+57*d
    let e := low q 4536 24 + e'.val
    let w := w+34825*(q+24*e-4536)
    w ≤ 2577078 →
    ∀ f' : Fin 2,
    let r := 700*b+750*c+750*d+600*e
    let f := low r 85050 288 + f'.val
    let w := w+4571*(r+288*f-85050)
    w ≤ 2577078 →
    let t := 1470*b+1925*c+2450*d+2800*e+2576*f
    let g := low t 476280 1600
    w+1062*(t+1600*g-476280) ≤ 2577078 → b=7 ∧ c=1 := by
  decide +kernel

set_option maxHeartbeats 650000 in
private theorem bound {b c d e f g s p q r t : Nat}
    (hs : 10*b+3*c = 72+s)
    (hp : 14*b+8*c+3*d = 252+p)
    (hq : 98*b+81*c+57*d+24*e = 4536+q)
    (hr : 700*b+750*c+750*d+600*e+288*f = 85050+r)
    (ht : 1470*b+1925*c+2450*d+2800*e+2576*f+1600*g = 476280+t)
    (hw : 174237*c + 71246*s + 341775*p + 34825*q + 4571*r + 1062*t ≤ 2577078) :
    b=7 ∧ c=1 := by
  let D := low (14*b+8*c) 252 3
  let E := low (98*b+81*c+57*d) 4536 24
  let F := low (700*b+750*c+750*d+600*e) 85050 288
  have hd : D ≤ d ∧ d-D < 3 := by unfold D low; omega
  have he : E ≤ e ∧ e-E < 4 := by unfold E low; omega
  have hf : F ≤ f ∧ f-F < 2 := by unfold F low; omega
  have ev := tree ⟨b,by omega⟩ ⟨c,by omega⟩
  dsimp only at ev
  have ev := ev (by omega) (by omega) ⟨d-D,hd.2⟩
  dsimp only at ev
  rw [show D+(d-D)=d by omega] at ev
  have ev := ev (by omega) ⟨e-E,he.2⟩
  dsimp only at ev
  rw [show E+(e-E)=e by omega] at ev
  have ev := ev (by omega) ⟨f-F,hf.2⟩
  dsimp only at ev
  rw [show F+(f-F)=f by omega] at ev
  have hg : low (1470*b+1925*c+2450*d+2800*e+2576*f) 476280 1600 ≤ g := by
    unfold low; omega
  apply ev (by omega)
  omega

theorem integer_cut {a b c d e f g : Nat}
    (hs : 72 ≤ 12*a+10*b+3*c)
    (hp : 252 ≤ 14*a+14*b+8*c+3*d)
    (hq : 4536 ≤ 84*a+98*b+81*c+57*d+24*e)
    (hr : 85050 ≤ 525*a+700*b+750*c+750*d+600*e+288*f)
    (ht : 476280 ≤ 980*a+1470*b+1925*c+2450*d+2800*e+2576*f+1600*g)
    (hw : 3857763*a + 174237*c +
      71246*(12*a+10*b+3*c-72) + 341775*(14*a+14*b+8*c+3*d-252) +
      34825*(84*a+98*b+81*c+57*d+24*e-4536) +
      4571*(525*a+700*b+750*c+750*d+600*e+288*f-85050) +
      1062*(980*a+1470*b+1925*c+2450*d+2800*e+2576*f+1600*g-476280) ≤ 2577078) :
    a=0 ∧ b=7 ∧ c=1 := by
  have ha : a=0 := by omega
  subst a
  refine ⟨rfl,bound (d:=d) (e:=e) (f:=f) (g:=g)
    (s:=10*b+3*c-72) (p:=14*b+8*c+3*d-252) (q:=98*b+81*c+57*d+24*e-4536)
    (r:=700*b+750*c+750*d+600*e+288*f-85050)
    (t:=1470*b+1925*c+2450*d+2800*e+2576*f+1600*g-476280)
    ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> omega

end Ternary.Active.Modular
