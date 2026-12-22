import Ternary.FlareFluxPanel
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

variable {A S M : List (Box (d+3))}

def panel (S : List (Box (d+3))) : Panel d := piece S

theorem sliced (S : List (Box (d+3))) (i j k : I) (t : Point d) :
    tally (panel S i j k) t = tally S (i,j,k,t) := by
  exact (faceMass k (face j (face i S)) t).trans
    ((faceMass j (face i S) (k,t)).trans (faceMass i S (j,k,t)))

theorem sliceEquation (h : Mixed (A++S) M) (i j k : I) (t : Point d) :
    tally A (i,j,k,t) + tally (panel S i j k) t + 2*tally (panel M i j k) t = 2 := by
  rw [sliced,sliced,←Cycle.count_join A S (i,j,k,t)];exact h _

theorem tailEq (A : List (Box (d+3))) (t : Point d) :
    arr A first second third (fun b => hit (tail b) t) =
      fun i j k => tally A (i,j,k,t) := by
  funext i j k;induction A with
  | nil => rfl
  | cons b L ih =>
    simp only [arr,total_cons,tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [EmberPattern.first,second,EmberPattern.third,tail,hit,Nat.mul_assoc]

theorem laws (h : Mixed (A++S) M) (p : Pairs A) :
    Legal (panel S) ∧ Legal (rotate (panel S)) := by
  have b (i j k) (t : Point d) : tally (panel S i j k) t ≤ 2 := by
    have := sliceEquation h i j k t;omega
  have z (t : Point d) : ∀ i j k, (tally A (i,j,k,t) + tally (panel S i j k) t)%2 = 0 := by
    intro i j k;have := sliceEquation h i j k t;omega
  have e (t : Point d) := evenLines (L:=A) (u:=first) (v:=second) (w:=third)
    (m:=fun b => hit (tail b) t) (fun b u => (p b u).1)
      (fun b u => (p b u).2.1) (fun b u => (p b u).2.2)
  refine ⟨⟨b,?_⟩,⟨fun i j k => b j i k,?_⟩⟩
  · intro j k t;have a := e t
    rw [tailEq] at a
    have v := a.1 j k
    have := z t 0 j k;have := z t 1 j k;have := z t 2 j k
    simp only [tri] at v ⊢;omega
  intro j k t;have a := e t
  rw [tailEq] at a
  have v := a.2.1 j k
  have := z t j 0 k;have := z t j 1 k;have := z t j 2 k
  simp only [tri,rotate] at v ⊢;omega

theorem windowEq (h : Mixed (A++S) M) (x : Window d) (i j k : I) :
    (tr A x i j k + tx (panel S) x i j k + 2 * tx (panel M) x i j k)%4=2 := by
  rw [projectedTrace,tx,tx,←mass_mul,←mass_add,←mass_add,
      funext (sliceEquation h i j k),mass_two]

theorem localGraph (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    9 ≤ marked A (tailVol x) + cube (near (panel S) (lit x)) + cube (seen (panel M) x)
       + grid (far (panel S) (lit x)) + grid (far (rotate (panel S)) (lit x)) :=
  twoAxes (u:=first) (v:=second) (w:=third) (fun b u => (p b u).1)
    (fun b u => (p b u).2.1) (fun b u => (p b u).2.2)
    _ _ _ (laws h p).1 (laws h p).2 (windowEq h x)

end Ternary.FlareFlux
