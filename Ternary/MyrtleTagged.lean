import Ternary.MyrtleLedger

/-! A marked central direction retains its own rounding even when two centres occur together. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {f : Plan d}

def tagged (L : List (Box d)) (f : Plan d) (s i j k : Fin d) :=
  if j=s then premium L f i j k else 0

def taggedFee (L : List (Box d)) (f : Plan d) (s i j k : Fin d) :=
  (Six (tagged L f s) i j k + 3)/4

theorem tag_le (L : List (Box d)) (f : Plan d) (s i j k : Fin d) :
    Six (tagged L f s) i j k ≤ Six (premium L f) i j k ∧
    Six (premium L f) i j k ≤ Six (bids L f) i j k := by
  have t (x y z) : tagged L f s x y z ≤ premium L f x y z ∧
      premium L f x y z ≤ bids L f x y z := by
    unfold tagged premium; grind
  have := t i j k
  have := t i k j
  have := t j i k
  have := t j k i
  have := t k i j
  have := t k j i
  unfold Six; omega

theorem Route.many (R : Route L f) (H : Base L) (s i j k : Fin d)
    (p : 0 < Six (tagged L f s) i j k)
    (q : Six (tagged L f s) i j k < Six (premium L f) i j k) :
    Six (bids L f) i j k ≤ size3 L i j k := by
  by_cases e : Distinct i j k
  · have a := (R.ceiling H i j k).1
    have b := (R.ceiling H j i k).1
    have c := (R.ceiling H k i j).1
    rw [← c12 L i j k] at b
    rw [c12 L k i j,c23 L i k j] at c
    rw [show size3 L i j k = Sora.count L i j k from ite_eq_left e]
    have pair : (Xi L i ≠ 0 ∧ Xi L j ≠ 0) ∨ (Xi L j ≠ 0 ∧ Xi L k ≠ 0) ∨
        (Xi L i ≠ 0 ∧ Xi L k ≠ 0) := by
      by_cases x : Xi L i = 0 <;> by_cases y : Xi L j = 0 <;>
        by_cases z : Xi L k = 0 <;> simp [x,y,z] <;>
        simp [Six,tagged,premium,x,y,z] at p q <;> grind
    rcases pair with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
      simp only [Six,liftCost,dead f x,dead f y] at a b c ⊢ <;> omega
  rw [R.diag_premiums e] at q; omega

theorem Route.tag_price (R : Route L f) (H : Base L) (s i j k : Fin d) :
    4*Six (bids L f) i j k + 5*Six (premium L f) i j k + 4*taggedFee L f s i j k ≤
    12*size3 L i j k + Six (tagged L f s) i j k := by
  have e := (R.price H i j k).1
  have r := tag_le L f s i j k
  unfold taggedFee bundles at *
  by_cases a : 0 < Six (tagged L f s) i j k
  · by_cases b : Six (tagged L f s) i j k < Six (premium L f) i j k
    · have := R.many H s i j k a b; omega
    omega
  omega

theorem Route.role (R : Route L f) (H : Base L) (s : Fin d) :
    4*demand L + 5*debt L + 4*((sumT (tagged L f s)+3)/4) ≤
      12*C L 3 + sumT (tagged L f s) := by
  have e : sumT (taggedFee L f s) = 6*sumT (once (taggedFee L f s)) := by
    apply sym_counts
    · intro i j k; unfold taggedFee; rw [six12 _ i j]
    · intro i j k; unfold taggedFee; rw [six23 _ i j]
    · intro i j k z
      have := (tag_le L f s i j k).1
      rw [R.diag_premiums z] at this
      unfold taggedFee; omega
  have b := monoT (F := Six (tagged L f s)) (G := fun i j k => 4 * taggedFee L f s i j k)
    (by intro i j k; unfold taggedFee; omega)
  rw [six_total,mulT,e] at b
  have t := monoT (F := fun i j k =>
      4*Six (bids L f) i j k + 5*Six (premium L f) i j k + 4*taggedFee L f s i j k)
    (G := fun i j k => 12*size3 L i j k + Six (tagged L f s) i j k) (R.tag_price H s)
  rw [addT,addT,addT,mulT,mulT,mulT,mulT,six_total,six_total,six_total,
    size_total,(H.aggregate f).1,(H.aggregate f).2,e] at t
  omega

theorem Base.tag_three (H : Base L) (f : Plan d) (s : Fin d) (p : Xi L s = 3) :
    sumT (tagged L f s) = 2*blanks L := by
  have t (i) : sumI (fun j => sumI (tagged L f s i j)) = 2*quiet L i := by
    have q : (fun j => sumI (tagged L f s i j)) =
        fun j => sumI (premium L f i s) * (if j=s then 1 else 0) := by
      funext j
      unfold tagged
      by_cases z : j=s
      · subst j; simp
      simp [z,sumI_zero]
    rw [q,sumI_mul,sumI_delta,Nat.mul_one]
    by_cases a : Xi L i = 0
    · have k := H.split f a s
      simp [quiet,a,loud,p] at k ⊢
      omega
    unfold premium; simp [dead f a,quiet,a,sumI_zero]
  have u := congrArg sumI (funext t)
  rw [sumI_mul] at u; exact u

end Ternary.Myrtle
