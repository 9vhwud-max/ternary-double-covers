import Ternary.SandpiperTwelve

/-! Count the minimum-size sections and the axes attaining all three minima. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

open Hazel (sumCuts cut_add)
open Sora (Z three)

def minimum (B : List (Box 8)) := if B.length=273 then 1 else 0

def uniformAxis (L : List (Box 9)) (i : Fin 9) :=
  if ∀ v : Z, (restrictList L i v).length=273 then 1 else 0

theorem width9 (L : List (Box 9)) : sumCuts List.length L=W L := by
  have a : (List.length : List (Box 8) → Nat)=
      fun B => total B (fun _ => 1) := by
    funext B; rw [total_const,Nat.one_mul]
  rw [a]
  refine (Yarrow.sections (fun _ => 1) L).trans ?_
  unfold W
  apply Sora.same; intro b _
  have := pairs_le b
  simp only [Nat.mul_one]; omega

theorem all_three (L : List (Box 9)) (i : Fin 9) :
    sum3 (fun v => minimum (restrictList L i v)) ≤ 2+uniformAxis L i := by
  unfold uniformAxis
  split
  · simp only [minimum,sum3]; split <;> split <;> split <;> omega
  next h =>
    let f (v : Z) := (restrictList L i v).length
    have e : ¬(f 0=273 ∧ f 1=273 ∧ f 2=273) := by
      intro a; apply h; intro v
      rcases three v with q|q|q <;> rw [q]
      · exact a.1
      · exact a.2.1
      · exact a.2.2
    unfold f at e; simp only [minimum,sum3]
    split <;> split <;> split <;> omega

theorem exact_sections {L : List (Box 9)} (h : Double L) (p : L.length≤511) :
    23≤sumCuts minimum L ∧ 5≤sumI (uniformAxis L) := by
  have m : sumCuts (fun _ => 274) L ≤
      sumCuts (fun B => B.length+minimum B) L := by
    apply integrate h; intro B e
    have := Wigeon.lower8 e; unfold minimum; split <;> omega
  rw [constant,cut_add,width9] at m
  have s : sumCuts minimum L ≤ sumI (fun i => 2+uniformAxis L i) :=
    sumI_mono (all_three L)
  rw [sumI_add,show sumI (fun _ : Fin 9 => 2)=18 by rfl] at s
  have := close h p; omega

end Ternary.Sandpiper
