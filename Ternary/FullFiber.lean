import Ternary.FullRise

/-! Rigidity at a fixed component rank. If every productive line in a
light fibre is pure strained, a low-degree endpoint would force a
forbidden aligned square on two of its missing axes. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {r : Nat} {K : Window d → Prop}
  {x : Window d} {i j k : Fin d} {a b c y z t : Fin 3}

private theorem anchor (x : Window d) (ij : i ≠ j) (a : axis x j = some b) (u : Cut) :
    (Corner.plane x ij).cell u (some b) = put x i u := by
  change put (put x i u) j (some b) = _
  rw [put_comm _ i j u _ ij,←a,put_back]

private theorem beam {B : Box d} (x : Window d) (ij : i ≠ j)
    (a : oddHit x B = 1) (q : oddHit (put x i (some y)) B = 1) (v : Cut) :
    oddHit (put x j v) B = oddHit (put (put x i (some y)) j v) B := by
  let g := Corner.plane x ij
  have e (u) : g.cell u (axis x j) = put x i u := by
    change put (put x i u) j (axis x j) = _
    rw [put_comm _ i j u _ ij,put_back]
  have x0 : oddHit (g.cell (axis x i) (axis x j)) B = 1 := by rw [e,put_back,a]
  have y0 : oddHit (g.cell (some y) (axis x j)) B = 1 := by rw [e,q]
  have s := paired_cols (g:=g) x0 y0 v
  unfold g Corner.plane at s; simp only [put_back] at s; exact s

def Shift (L : List (Box d)) (x : Window d) (i j : Fin d) (a b c : Fin 3) :=
  axis x j = some a ∧ Triple a b c ∧ serves L i (put x j (some b)) ∧
  ∀ B ∈ L, oddHit x B = 1 ↔ oddHit (put x j (some b)) B = 1

namespace Saturated
variable (f : Saturated L r K)
include f

theorem shift (hx : K x) (ri : rank L i=r) (rj : rank L j=r) (ij : i ≠ j)
    (hi : serves L i x) (off : ¬serves L j x) (tr : Triple y t z) (ax : axis x i=some z) :
    ∃ a b c, Shift L x i j a b c := by
  have u := f.purely hx ri hi
  obtain ⟨jy,jt⟩ := f.grow hx ri rj ij hi tr (by rw [←ax,put_back]; exact off)
  have hy := f.closed hx ri (some y)
  obtain ⟨a,b,c,ha,s,hb⟩ := f.other hy rj ri (Ne.symm ij) jy (keep hi _)
  rw [axis_put_other _ _ _ _ ij] at ha
  rw [put_comm _ i j _ _ ij] at hb
  have vi := keep hb (axis x i)
  rw [put_twice,put_comm _ j i _ _ (Ne.symm ij),put_back] at vi
  refine ⟨a,b,c,ha,s,vi,?_⟩
  let g := Corner.plane x ij
  have uu : pure L i (g.cell none (some a)) := by rw [anchor x ij ha]; exact u
  have vv : pure L i (g.cell none (some b)) := by
    change pure L i (put (put x i none) j (some b))
    rw [put_comm _ i j _ _ ij]; exact f.purely (f.closed hx rj _) ri vi
  have pp : pure L j (g.cell (some y) none) := f.purely hy rj jy
  have qq : pure L j (g.cell (some t) none) := f.purely (f.closed hx ri _) rj jt
  have ll : count L (g.cell (some z) (some c)) ≤ 2 := f.light (f.closed (f.closed hx ri _) rj _)
  intro B m
  have e : g.cell (some z) (some a) = x := by rw [anchor x ij ha,←ax,put_back]
  have e' : g.cell (some z) (some b) = put x j (some b) := by
    change put (put x i (some z)) j (some b) = _
    rw [←ax,put_back]
  have v := fold_side (g:=g) tr s uu vv pp qq ll m
  have w := fold_side (g:=g) tr (show Triple b a c from ⟨Ne.symm s.1,s.2.2,s.2.1⟩) vv uu pp qq ll m
  rw [e,e'] at v w
  exact ⟨v,w⟩

private theorem remains (hx : K x) (rj : rank L j=r) (rk : rank L k=r) (jk : j ≠ k)
    (v : Shift L x i j a b c) {a' b' c' : Fin 3} (w : Shift L x i k a' b' c') :
    ¬serves L k (put x j (some b)) := by
  intro bad
  let u := put x j (some b)
  have p : pure L k (put u k none) := f.purely (f.closed hx rj _) rk bad
  have ax : axis u k = some a' := by unfold u; rw [axis_put_other _ _ _ _ jk,w.1]
  have m2 := pos_of_pure p a'
  rw [put_twice,←ax,put_back] at m2
  have h1 := joined p w.2.1
  rw [←ax,put_back] at h1
  have all (B) (m : B ∈ L) : oddHit u B ≤ together u (put u k (some b')) B := by
    by_cases hit : oddHit u B = 1
    · have fromX := (v.2.2.2 B m).mpr hit
      have fromK := (w.2.2.2 B m).mp fromX
      have dest : oddHit (put u k (some b')) B = 1 :=
        (beam x jk fromX hit (some b')).symm.trans fromK
      simp [together,hit,dest]
    unfold oddHit at hit ⊢; omega
  have g := total_le L _ _ all
  unfold count at m2; omega

theorem impossible (hx : K x) (ri : rank L i=r) (hi : serves L i x)
    (tr : Triple y t z) (ax : axis x i=some z) (low : crowd L x ≤ 3) : False := by
  obtain ⟨j,k,rj,rk,jk,ij,ik,nj,nk⟩ := f.two_off hx ri hi low
  obtain ⟨a,b,c,v⟩ := f.shift hx ri rj ij hi nj tr ax
  obtain ⟨a',b',c',w⟩ := f.shift hx ri rk ik hi nk tr ax
  have pj (j) (rj : rank L j=r) (ij : i ≠ j) (nj : ¬serves L j x) :=
    (f.grow hx ri rj ij hi tr (by rw [←ax,put_back]; exact nj)).1
  have k1 := pj k rk ik nk
  have j1 := pj j rj ij nj
  have k2 := (f.grow (f.closed hx rj (some b)) ri rk ik v.2.2.1 tr
    (by rw [←axis_put_other x j i (some b) (Ne.symm ij)] at ax
        rw [←ax,put_back]; exact f.remains hx rj rk jk v w)).1
  have j2 := (f.grow (f.closed hx rk (some b')) ri rj ij w.2.2.1 tr
    (by rw [←axis_put_other x k i (some b') (Ne.symm ik)] at ax
        rw [←ax,put_back]; exact f.remains hx rk rj (Ne.symm jk) w v)).1
  rw [put_comm _ _ _ _ _ (Ne.symm ij)] at k2
  rw [put_comm _ _ _ _ _ (Ne.symm ik)] at j2
  let Y := put x i (some y)
  let g := Corner.plane Y jk
  have hy : K Y := f.closed hx ri _
  have ua : axis Y k = some a' := by unfold Y; rw [axis_put_other _ _ _ _ ik,w.1]
  have va : axis Y j = some a := by unfold Y; rw [axis_put_other _ _ _ _ ij,v.1]
  have u : pure L j (g.cell none (some a')) := by
    rw [anchor Y jk ua]; exact f.purely hy rj j1
  have u' : pure L j (g.cell none (some b')) := by
    change pure L j (put (put Y j none) k (some b'))
    rw [put_comm _ j k _ _ jk]; exact f.purely (f.closed hy rk _) rj j2
  have p : pure L k (g.cell (some a) none) := by
    change pure L k (put (put Y j (some a)) k none)
    rw [←va,put_back]; exact f.purely hy rk k1
  have q : pure L k (g.cell (some b) none) := f.purely (f.closed hy rj _) rk k2
  have light : count L (g.cell (some c) (some c')) ≤ 2 := f.light (f.closed (f.closed hy rj _) rk _)
  obtain ⟨B,m,bx,by'⟩ : ∃ B ∈ L, oddHit x B = 1 ∧ oddHit Y B = 1 := by
    have e := joined (f.purely hx ri hi) (show Triple z y t from ⟨Ne.symm tr.2.1,Ne.symm tr.2.2,tr.1⟩)
    rw [←ax,put_back] at e
    apply Classical.byContradiction; intro no
    have f (B) (m : B ∈ L) : together x Y B ≤ 0 := by
      simp [together,show ¬(oddHit x B = 1 ∧ oddHit Y B = 1) from fun p => no ⟨B,m,p⟩]
    have l := total_le L _ (fun _ => 0) f
    rw [total_const,Nat.zero_mul] at l
    unfold Y at l; omega
  apply no_square (g:=g) v.2.1 w.2.1 u u' p q light m
  · rw [anchor Y jk ua,←va,put_back]; exact by'
  · rw [anchor Y jk ua]
    exact (beam x ij bx by' (some b)).symm.trans ((v.2.2.2 B m).mp bx)
  change oddHit (put (put Y j (some a)) k (some b')) B = 1
  rw [←va,put_back]
  exact (beam x ik bx by' (some b')).symm.trans ((w.2.2.2 B m).mp bx)

end Saturated

theorem empty_fiber (h : Double L) (w : Five L) (r : Nat) (K : Window d → Prop)
    (closed : ∀ {x i}, K x → rank L i=r → ∀ u, K (put x i u))
    (light : ∀ {x}, K x → count L x ≤ 2)
    (purely : ∀ {x i}, K x → rank L i=r → serves L i x → pure L i (put x i none))
    {x : Window d} {i : Fin d} (hx : K x) (ri : rank L i=r) (s : serves L i x) : False := by
  have f : Saturated L r K := ⟨h,w,closed,light,purely⟩
  obtain ⟨z,low⟩ := f.low hx ri s
  obtain ⟨y,t,tr⟩ : ∃ y t, Triple y t z := by
    rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl
    · exact ⟨1,2,by unfold Triple; decide⟩
    · exact ⟨0,2,by unfold Triple; decide⟩
    · exact ⟨0,1,by unfold Triple; decide⟩
  exact f.impossible (closed hx ri _) ri (keep s _) tr (axis_put_self _ _ _) low

end Ternary.Active.Refine.Foot.Offset
