import Ternary.OuzelGate

/-! Factor point counts for occurrences supported on one pair. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def spanSum (b : Box d) : Trace d → Nat
  | [] => 0
  | (x,_)::t => spanSum b t + wide b x

def prodHits (b : Box d) : Trace d → Nat
  | [] => 1
  | (x,v)::t => prodHits b t * touch b x v

def footprint (b : Box d) (t : Trace d) :=
  if pairs b=spanSum b t then prodHits b t else 0

structure Within (b : Box d) (i j : Fin d) : Prop where
  card : pairs b=wide b i+wide b j
  other : ∀ x, i≠x → j≠x → wide b x=0

theorem within_pair (ij : i≠j) (e : pairs b=wide b i+wide b j) : Within b i j := by
  refine ⟨e,fun x a c => ?_⟩
  have := wide3 b ij a c; omega

theorem Within.tally (H : Within b i j) (ij : i≠j) (t : Trace d)
    (a : (t.map Prod.fst).Nodup) :
    spanSum b t+lost b i (probe t i)+lost b j (probe t j)=pairs b := by
  induction t with
  | nil => simpa only [spanSum,show probe ([] : Trace d) i=none by rfl,
      show probe ([] : Trace d) j=none by rfl,lost,Nat.zero_add] using H.card.symm
  | cons p t ih =>
    rcases p with ⟨x,v⟩
    simp only [List.map,List.nodup_cons] at a
    have q := ih a.2
    rw [spanSum,probe_cons,probe_cons]
    by_cases ix : i=x
    · subst x
      rw [probe_none t i a.1] at q
      simp only [ite_true,ite_eq_right ij.symm,lost] at q ⊢
      omega
    by_cases jx : j=x
    · subst x
      rw [probe_none t j a.1] at q
      simp only [ite_true,ite_eq_right ij,lost] at q ⊢
      omega
    rw [ite_eq_right ix,ite_eq_right jx,H.other x ix jx,Nat.add_zero]; exact q

theorem hits_factor (b : Box d) (ij : i≠j) (t : Trace d) (a : (t.map Prod.fst).Nodup) :
    prodHits b t=tailHits b i j t*pick b i (probe t i)*pick b j (probe t j) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨x,v⟩
    simp only [List.map,List.nodup_cons] at a
    rw [prodHits,ih a.2,tailHits,probe_cons,probe_cons]
    by_cases ix : i=x
    · subst x
      simp only [probe_none t i a.1,true_or,ite_true,
        ite_eq_right ij.symm,pick,Nat.mul_one]
      exact Nat.mul_right_comm ..
    by_cases jx : j=x
    · subst x
      simp only [probe_none t j a.1,or_true,ite_true,
        ite_eq_right ij,pick,Nat.mul_one]
    have e : ¬(i=x ∨ j=x) := fun h => Or.elim h ix jx
    rw [ite_eq_right e,ite_eq_right ix,ite_eq_right jx]
    rw [Nat.mul_right_comm _ (touch b x v),Nat.mul_right_comm _ (touch b x v)]

theorem Within.fact (H : Within b i j) (ij : i≠j) (t : Trace d)
    (a : (t.map Prod.fst).Nodup) :
    footprint b t = tailHits b i j t * gate b i (probe t i) * gate b j (probe t j) := by
  have := H.tally ij t a
  unfold footprint gate
  rw [hits_factor b ij t a]
  by_cases f : lost b i (probe t i)=0
  · rw [ite_eq_left f]
    by_cases g : lost b j (probe t j)=0
    · rw [ite_eq_left g,ite_eq_left (show pairs b=spanSum b t by omega)]
    rw [ite_eq_right g,Nat.mul_zero,ite_eq_right (show pairs b≠spanSum b t by omega)]
  rw [ite_eq_right f,Nat.mul_zero,Nat.zero_mul,ite_eq_right (show pairs b≠spanSum b t by omega)]

end Ternary.Ouzel
