import Ternary.PetroniaPin

/-! Two singleton labels above a faulty projection must agree in the suffix. -/
namespace Ternary.Petronia
open Lower Chart
set_option maxHeartbeats 2710000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

variable {a z : Box (d+1)}

def TwoHeads (B : List (Box (d+1))) (a z : Box (d+1)) :=
  ∀ t∈B, shows none t.1=1 → label a=label t ∨ label z=label t

theorem restricted (ha : ∃ i, lid a.1=some (.one i)) (hz : Aligned (label a.2) (label z.2))
    (hn : label a.2≠label z.2) (hh : TwoHeads B a z) (w : Window (d+1)) :
    total (B.filter (like a)) (vol w)%2 =
      (factor a w * total B (vol (d:=d+1) (none,pin a.2 w.2)))%2 := by
  obtain ⟨i,hi⟩ := ha
  induction B with
  | nil => simp
  | cons t B ih =>
    have ht := hh t List.mem_cons_self
    have he := ih (fun _ h => hh _ (List.mem_cons_of_mem _ h))
    rw [List.filter_cons,total_cons,Nat.mul_add]
    by_cases h : label a=label t
    · have heq : label a.2=label t.2 := congrArg (fun e : Sheet (d+1) => e.2) h
      have hm : isPair a.1≠1 := by
        intro hv
        simp [lid,hv] at hi
      have hv : vol w t = factor a w * vol (d:=d+1) (none,pin a.2 w.2) t := by
        rw [match_total h w]
        simp only [vol,veil,ite_eq_right hm,pin_same heq]
      have ha : like a t=true := by simp [like,h]
      rw [ite_eq_left ha,total_cons,hv]
      omega
    have hv : vol (d:=d+1) (none,pin a.2 w.2) t%2=0 := by
      by_cases hs : shows none t.1=1
      · have ht' : label z.2=label t.2 := congrArg (fun e : Sheet (d+1) => e.2)
          ((ht hs).resolve_left h)
        have ht'' : label a.2≠label t.2 := fun hv => hn (hv.trans ht'.symm)
        rw [ht'] at hz
        simp [vol,pin_diff hz ht'']
      have h0 : overlap none t.1%2=0 := by
        have hx : ∀ u, shows none u≠1 → overlap none u%2=0 := by
          intro u; cases u <;> rename_i i <;> revert i <;> decide
        exact hx _ hs
      change (overlap none t.1 * vol (pin a.2 w.2) t.2)%2=0
      rw [Nat.mul_mod,h0];simp
    have hf : like a t≠true := by simp [like,h]
    rw [ite_eq_right hf,he,Nat.add_mod,Nat.mul_mod (factor a w) (vol (d:=d+1) (none,pin a.2 w.2) t),hv]
    simp

theorem coincide (h : Even B) (hc : Clash (label a) (label z))
    (hz : Aligned (label a) (label z)) (hh : TwoHeads B a z)
    (hn : ¬Even (B.filter (like a))) : label a.2=label z.2 := by
  apply Classical.byContradiction
  intro he
  obtain ⟨i,_,hi,_⟩ := hc
  apply hn
  intro w
  rw [restricted (a:=a) ⟨i,hi⟩ hz.2 he hh w,Nat.mul_mod]
  have : total B (vol (d:=d+1) (none,pin a.2 w.2))%2=0 := h _
  rw [this]; simp

end Ternary.Petronia
