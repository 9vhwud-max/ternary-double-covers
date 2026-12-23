import Ternary.PinePanel

/-! Two budgets on the same reverse images: the unmarked-corner bill and the Turán bill. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

open Square
open PineTest (dark)
noncomputable def net (L : List (Box d)) (p : Box d) (c : Window d) :=
  sumI (fun i => sumI (link L p c i))

theorem bills (h : Double L) (w : Window d) (p : Box d) (hp : p ∈ units L w) :
    net L p w ≤ sq p (dark p L w) ∧ 3*net L p w ≤ 2*(excluded L w p)^2 := by
  let z := fun i => isPair (axis p i)*ex L w i
  have paid {i j : Fin d} (e : arm L p w i j) : z i = 1 := by
    obtain ⟨n,q,t,-⟩ := e
    have hn : (units L w).length ≠ 2 := by omega
    simp [z,t,ex,q,hn]
  constructor
  · unfold net sq ps
    apply sumI_mono
    intro i
    rw [← sumI_mul]
    apply sumI_mono
    intro j
    by_cases hl : link L p w i j = 0
    · rw [hl]; exact Nat.zero_le _
    obtain ⟨-,e,f⟩ := link_iff.mp (by omega : 0 < link L p w i j)
    have hz : goodN L w = 0 := by
      have he (a : Fin d) : good L w a = 0 := by
        have hu := good_bit L w a
        by_cases ht : good L w a = 1
        · have := (good_shape (good_prod h w a ht)).1
          have := e.1
          omega
        omega
      rw [goodN, funext he, sumI_zero]
    simp only [pairDir,e.2.2.1,f.2.2.1,dark,hz,ite_true,e.2.2.2.2.2,f.2.2.2.2.2,Nat.mul_one]
    exact link_bit L p w i j
  · have hs := link_symm L p w
    have he : Graph.cost (link L p w) z = net L p w := by
      unfold Graph.cost Graph.degree Graph.nb net
      simp only [← sumI_mul]
      apply congrArg sumI; funext i
      apply congrArg sumI; funext j
      by_cases hl : link L p w i j = 0
      · simp [hl]
      obtain ⟨-,e,f⟩ := link_iff.mp (by omega : 0 < link L p w i j)
      rw [paid e,paid f,Nat.one_mul,Nat.one_mul]
    rw [← he]
    exact Graph.four_free (link L p w) z (link_bit L p w) hs (no_four h hp)

private theorem relabel (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j) :
    total (units L c) (fun b => rectangle L b c i j) ≤
      total (units L c) (fun p => link L p (flip p (flip p c i) j) i j) := by
  by_cases hi : good L c i = 1
  · have he := (good_shape (good_prod h c i hi)).1
    obtain ⟨b,p,hu⟩ : ∃ b p, units L c = [b,p] := by
      generalize units L c = us at he ⊢
      cases us with
      | nil => contradiction
      | cons a tail =>
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj he)
        exact ⟨a,v,rfl⟩
    have hb := rect_link h c i j hne b p (.inl hu)
    have hp := rect_link h c i j hne p b (.inr hu)
    rw [hu]
    simp only [total_cons, total_nil, Nat.add_zero]
    omega
  · have hz : good L c i = 0 := by have := good_bit L c i; omega
    apply total_le
    intro b _
    simp [rectangle, hz]

private noncomputable def routePrice (L : List (Box d)) (i j : Fin d) (b : Box d) (c : Window d) :=
  good L c i * (if j=i then 1 else 0) + link L b c i j

private theorem routePrice_sum (L : List (Box d)) (b : Box d) (c : Window d) :
    sumI (fun i => sumI (fun j => routePrice L i j b c)) = goodN L c + net L b c := by
  unfold routePrice
  simp only [sumI_add, sumI_mul, sumI_delta, Nat.mul_one]
  rfl

private theorem route_pair (P Q : Nat) (h : Double L) (i j : Fin d) :
    total L (fun b => walk P Q b (fun c => rectangle L b c i j)) ≤
      total L (fun b => walk P Q b (routePrice L i j b)) := by
  by_cases he : i = j
  · subst j
    apply total_le
    intro b _
    apply walk_mono
    intro c _
    have hg := good_bit L c i
    have ht : good L c i = 0 ∨ good L c i = 1 := by omega
    rcases ht with ht|ht <;> simp [rectangle, routePrice, good_flip, ht]
  · have hp (b : Box d) :
        walk P Q b (routePrice L i j b) =
          walk P Q b (fun c => link L b (flip b (flip b c i) j) i j) := by
      have hv (c : Window d) : routePrice L i j b c = link L b c i j := by
        simp [routePrice, Ne.symm he]
      have ew := walk_flip P Q b i (fun c => routePrice L i j b (flip b c j))
      rw [walk_flip] at ew
      simpa only [hv] using ew.symm
    simp only [hp, walk_total]
    exact census_mono P Q (fun c => relabel h c i j he)

theorem reverse_moves (P Q : Nat) (h : Double L) :
    total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + net L b c)) := by
  have he := sumI_mono (fun i => sumI_mono (fun j => route_pair P Q h i j))
  simp only [sumI_swap, ← walk_axes, routePrice_sum] at he
  apply Nat.le_trans he
  rw [walk_total]
  exact Nat.le_refl _

def gains (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun b => 180*(pairs b * goodN L c) + 168*goodN L c + 100*(excluded L c b)^2)

def losses (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun _ => 290*(goodN L c)^2)

theorem moments (P Q : Nat) (h : Double L) :
    census P Q (losses L) ≤ census P Q (gains L) := by
  have hm := total_le L _ _ (fun b hb => pine_walk b L P Q hb)
  have hr := reverse_moves P Q h
  have hb := census_mono P Q (fun c => total_le (units L c) _ _
    (fun p hp => (bills h c p hp).1))
  have ht := census_mono P Q (fun c => total_le (units L c) _ _
    (fun p hp => (bills h c p hp).2))
  simp only [walk_add, walk_mul, total_plus,total_scale] at hm
  rw [walk_total P Q L (fun _ c => goodN L c ^ 2),
      walk_total P Q L (fun b c => sq b (dark b L c))] at hm
  have hw := walk_total P Q L (fun b c => pairs b * goodN L c)
  simp only [walk_mul] at hw
  rw [hw] at hm
  unfold losses gains
  simp only [total_plus,total_scale,census_add,census_mul] at hr ht ⊢
  omega

end Ternary.Chart.Pine
