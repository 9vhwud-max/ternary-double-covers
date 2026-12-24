import Ternary.HarrierTight

/-! Projecting an actual pair onto the three child graphs. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {n : Nat} {A : List (Box (n+1))} {r t u' : Fin (n+1)} {p q : Fin n}


open Zinc

def edge (L : List (Box d)) (i j k : Fin d) (v : Z) :=
  Wagtail.loadAt L j k i v

theorem edge_symm (L : List (Box d)) (i j k : Fin d) :
    edge L i j k=edge L i k j := funext fun v => congrFun (Wagtail.load_rev L j k i) v

theorem edge_sum (L : List (Box d)) (D : Distinct i j k) :
    sum3 (edge L i j k)=Xij L j k + 2*count L i j k := by
  have s := Wagtail.load_sum L (i:=j) (j:=k) (k:=i) ⟨D.2.2,D.1.symm,D.2.1.symm⟩
  unfold count at s ⊢
  rw [cube23 j k i,cube12 j i k] at s
  exact s

theorem edge_eq (L : List (Box d)) (D : Distinct i j k) (z : Xij L j k=0) :
    edge L i j k=packet L i j k := by
  funext v
  unfold edge Wagtail.loadAt Wagtail.packet packet freqAt
  rw [cube23 j k i,cube12 j i k]
  apply same; intro b hb
  have t := term hb (pair j k)
  rw [Sora.pair_total _ D.2.2,z] at t
  dsimp only
  rw [Nat.eq_zero_of_le_zero t,Nat.zero_add]

theorem edge_cut (A : List (Box (n+1))) (D : Distinct r t u')
    (K : Keeps r t p) (M : Keeps r u' q) (v : Z) :
    edge A r t u' v = Xij (restrictList A r v) p q := by
  rw [← Sora.pair_total _ (separate K M D.2.2)]
  unfold edge Wagtail.loadAt freqAt
  rw [restrict_total]
  apply same; intro x _
  have z := wide3 x D.1 D.2.1 D.2.2
  have e := wide_bit x r
  unfold Wagtail.packet pair cube
  rw [show wide (shrink x r) p=wide x t from congrArg isPair (K x),
    show wide (shrink x r) q=wide x u' from congrArg isPair (M x)]
  have g : pairs (shrink x r)+wide x r=pairs x := (pairs_shrink x r).symm
  grind

theorem Core.old (H : Core L) (D : Distinct i j k) (z : 0<Xij L j k) :
    sum3 (edge L i j k)=Xij L j k := by
  rw [edge_sum L D]
  by_cases e : count L i j k=0
  · rw [e,Nat.mul_zero,Nat.add_zero]
  have := (H.rigid D (by omega)).1.c; omega

theorem Core.new (H : Core L) (D : Distinct i j k) (z : Xij L j k=0) :
    (sum3 (edge L i j k)=0 ∧ ∀ v, edge L i j k v=0) ∨
    (sum3 (edge L i j k)=10 ∧ ∀ v, 2≤edge L i j k v ∧ edge L i j k v≤4) := by
  by_cases e : count L i j k=0
  · have s := edge_sum L D
    rw [e,z] at s
    exact .inl ⟨s,fun v => Nat.eq_zero_of_le_zero (Nat.le_trans (sum3ge (edge L i j k) v) (Nat.le_of_eq s))⟩
  obtain ⟨_,a,b,_⟩ := H.rigid D (by omega)
  right; constructor
  · rw [edge_sum L D,z,a]
  · rw [edge_eq L D z]; exact b

end Ternary.Harrier
