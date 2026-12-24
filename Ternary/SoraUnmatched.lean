import Ternary.SoraMatched

/-! Joint lower bounds for the three projections of an unmatched support. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

structure Loose (L : List (Box d)) (i j k : Fin d) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  a : Xij L i j = 0
  b : Xij L i k = 0
  c : Xij L j k = 0

theorem Loose.swap (U : Loose L i j k) : Loose L j i k :=
  ⟨U.ij.symm,U.jk,U.ik,(Xij_symm L _ _).trans U.a,U.c,U.b⟩

theorem Loose.turn (U : Loose L i j k) : Loose L i k j :=
  ⟨U.ik,U.ij,U.jk.symm,U.b,U.a,(Xij_symm L _ _).trans U.c⟩

theorem Loose.rev (U : Loose L i j k) : Loose L k j i := U.swap.turn.swap

theorem Loose.only (U : Loose L i j k) (H : Hub L s o)
    (hb : b ∈ L) (e : pairs b ≠ 1) :
    cube i j k b = if pairs b = wide b i + wide b j + wide b k then 1 else 0 := by
  have := H.positive hb
  have x : ¬ (pairs b = 2 ∧ wide b i = 1 ∧ wide b j = 1) :=
    fun a => forbid U.ij U.a hb a.1 a.2.1 a.2.2
  have y : ¬ (pairs b = 2 ∧ wide b i = 1 ∧ wide b k = 1) :=
    fun a => forbid U.ik U.b hb a.1 a.2.1 a.2.2
  have z : ¬ (pairs b = 2 ∧ wide b j = 1 ∧ wide b k = 1) :=
    fun a => forbid U.jk U.c hb a.1 a.2.1 a.2.2
  have := wide_bit b i; have := wide_bit b j; have := wide_bit b k
  unfold cube; split <;> split <;> omega

/-- Projection on the endpoints, dropping the middle argument. -/
def Active (L : List (Box d)) (i j k : Fin d) :=
  ∃ v w, face L (cube i j k) i k v w % 2 = 1

theorem Active.rev (A : Active L i j k) : Active L k j i := by
  obtain ⟨v,w,e⟩ := A
  refine ⟨w,v,?_⟩; rw [cube13 k j i,face_flip]; exact e

theorem Loose.stripe (U : Loose L i j k) (H : Hub L s o) (v w : Z)
    (a : face L (cube i j k) i k v w % 2 = 1) (u : Z) :
    1 ≤ absent L (fun b => cube i j k b * touch b i v * touch b k w) j u := by
  let F := fun b => cube i j k b * touch b i v * touch b k w
  have q : Quiet L s i j k :=
    ⟨fun _ => ⟨U.a,U.b⟩,fun _ => ⟨U.a,U.c⟩,fun _ => ⟨U.b,U.c⟩⟩
  have t := after_even H U.ij U.ik U.jk q v u w (cube i j k)
    (fun _ hb => U.only H hb) (fun b _ e => by simp [cube,e])
  change freqAt L F j u % 2 = 0 at t
  change total L F % 2 = 1 at a
  change 1 ≤ absent L F j u
  have := split_total L F j u; omega

theorem Loose.odd_heavy (U : Loose L i j k) (H : Hub L s o) (v w : Z)
    (a : face L (cube i j k) i k v w % 2 = 1) :
    3 ≤ face L (cube i j k) i k v w := by
  let F := fun b => cube i j k b * touch b i v * touch b k w
  have q (u : Z) : 1 ≤ absent L F j u := U.stripe H v w a u
  have t := absent_sum L F j (fun b e => cube_second (i := i) (k := k)
    (by intro z; simp [F,z] at e))
  have := q 0; have := q 1; have := q 2
  change 3 ≤ total L F; unfold sum3 at t; omega

theorem Loose.spread (U : Loose L i j k) (H : Hub L s o)
    (a : Active L i j k) (u : Z) : 1 ≤ absent L (cube i j k) j u := by
  obtain ⟨v,w,h⟩ := a
  refine Nat.le_trans (U.stripe H v w h u) ?_
  exact Nat.le_trans (drop_hit L (fun b => cube i j k b * touch b i v) k j w u)
    (drop_hit L (cube i j k) i j v u)

theorem Loose.three (U : Loose L i j k) (H : Hub L s o) (a : Active L i j k) :
    3 ≤ count L i j k := by
  have t := absent_sum L (cube i j k) j (fun _ => cube_second)
  have := U.spread H a 0; have := U.spread H a 1; have := U.spread H a 2
  unfold sum3 at t; unfold count; omega

theorem Loose.four (U : Loose L i j k) (H : Hub L s o)
    (a : Active L i j k) (c : Active L j i k) : 4 ≤ count L i j k := by
  obtain ⟨v,w,h⟩ := a
  have q := U.swap.spread H c v
  rw [cube12 j i] at q
  have z : face L (cube i j k) i k v w ≤ freqAt L (cube i j k) i v :=
    total_le _ _ _ (fun b _ => mul_le_hit b k w _)
  have := U.odd_heavy H v w h; have := split_total L (cube i j k) i v
  unfold count; omega

theorem two_odd (p : Z → Nat) (e : sum3 p % 2 = 0) (w : Z) (h : p w % 2 = 1) :
    ∃ x, x ≠ w ∧ p x % 2 = 1 := by
  obtain ⟨a,c,ha,hc,ac⟩ := other w
  rw [perm3 _ ha hc ac] at e
  by_cases r : p a % 2 = 1
  · exact ⟨a,ha,r⟩
  · exact ⟨c,hc,by omega⟩

theorem joint_gap (L : List (Box d)) (i j k : Fin d) (v w x : Z) (xw : x ≠ w) :
    face L (cube i j k) i k v w + face L (cube i j k) i k v x +
      absent L (cube i j k) k w + absent L (cube i j k) k x ≤
    total L (cube i j k) + freqAt L (cube i j k) i v := by
  unfold face absent freqAt
  simp only [← total_plus]
  apply total_le; intro b _
  by_cases e : cube i j k b = 0
  · simp [e]
  have t := cube_third e
  have y : touch b k w = 1 ∨ touch b k x = 1 := by
    unfold touch; unfold wide at t
    cases u : axis b k <;> simp [u,isPair,Side.hit] at t ⊢ <;> grind
  rcases hit_bit b i v with a|a <;> rcases hit_bit b k w with c|c <;>
    rcases hit_bit b k x with f|f <;> simp [miss,a,c,f] <;> omega

/-- Two odd entries in one row cost at least six hits, and two other
active projections force the two distinct omissions on that row's axis. -/
theorem Loose.five (U : Loose L i j k) (H : Hub L s o)
    (a : Active L i j k) (c : Active L j i k) (e : Active L i k j) :
    5 ≤ count L i j k := by
  obtain ⟨v,w,h⟩ := a
  have t : sum3 (face L (cube i j k) i k v) % 2 = 0 := by
    rw [face_sum L _ _ _ _ 1 (fun _ => cube_third)]; omega
  obtain ⟨x,xw,hx⟩ := two_odd _ t w h
  have q := U.swap.spread H c v
  have r := U.turn.spread H e w
  have p := U.turn.spread H e x
  rw [cube12 j i] at q
  rw [cube23 i k j] at r p
  have := U.odd_heavy H v w h; have := U.odd_heavy H v x hx
  have := split_total L (cube i j k) i v
  have := joint_gap L i j k v w x xw
  unfold count; omega

end Ternary.Sora
