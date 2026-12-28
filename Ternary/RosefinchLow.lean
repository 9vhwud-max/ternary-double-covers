import Ternary.RosefinchVanish

/-! The matched low bit always has nonnegative sign. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem one_first {a} (g : Single B a) (x : t∈B) (h : Aligned r B) :
    zed r.1=1 := by
  have e : zed r.1=zed t.1 := h t x 0
  rw [e,g t x];rfl

theorem pair_first (g : DoubleSide B) (x : t∈B) (h : Aligned r B) :
    ∃ u, r.1=.omitOne u := by
  have e : zed r.1=zed t.1 := h t x 0
  rw [g t x] at e
  cases w : r.1 with
  | omitOne u => exact ⟨u,rfl⟩
  | one u => simp [w,zed] at e

theorem singleton_row {a} (h : Single B a) : crop (some a) B = Row B := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have e : shows (some a) (.one a)=1 := (by decide : ∀ x, shows (some x) (.one x)=1) a
    rw [crop,h b List.mem_cons_self,e,ite_eq_left rfl,ih (fun c g => h _ (List.mem_cons_of_mem b g))]
    rfl

theorem pair_nil (h : DoubleSide B) : crop none B=[] := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have e : shows none b.1=0 :=
      (by intro x;cases x <;> rename_i v <;> revert v <;> decide : ∀ x, zed x=0 → shows none x=0) b.1 (h b List.mem_cons_self)
    rw [crop,e,ite_eq_right (by decide : (0:Nat)≠1)]
    exact ih (fun c g => h _ (List.mem_cons_of_mem b g))

theorem parity (h : Panel L) (e : Aligned b L) :
    coeff b (sheet L low) = ↑(census 1 1 (sheet L low)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases m : L=[]
    · subst L
      obtain ⟨p,q⟩ := no_panel b low rfl
      rw [p,q];rfl
    obtain ⟨c,x⟩ := List.exists_mem_of_ne_nil L m
    rcases fork h with g|⟨v,g⟩
    · obtain ⟨u,t⟩ := pair_first g x e
      have l (a : Fin 3) := ih (panel_sub h (crop_row _ (some a)))
        (align_sub e (crop_row _ (some a)))
      rw [pair_coeff g,pair_count g,t]
      simp [pick,zero_sheet,coeff_zero,census_const,l]
    have f := ih (panel_sub h (L:=Row L) (fun _ q => q)) (align_sub e (fun _ q => q))
    rw [one_coeff b g low rfl,one_count g low rfl,one_first g x e,f]
    omega

end Ternary.Rosefinch
