import Ternary.UmbraCut

/-! The unrestricted child of length twenty-one. The exceptional
case of many pair types is easier: its energy cut is large. -/
namespace Ternary.Umbra
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
set_option maxHeartbeats 3900000
variable {d : Nat} {A M : List (Box d)}

theorem price (p : FlareCut.Balanced A) (h : Fills A M) (i : Fin d) (k : Nat) :
    let f := total A (Sail.tag i)
    6*2^(k+1)*2^d + f*(A.length-f) ≤ rate k A.length + 6*2^(k+1)*M.length := by
  have z := census_mono 1 1 h
  rw [census_const,census_add,census_count,Nat.one_mul,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  have y := Nat.mul_le_mul_left (6*2^(k+1)) z
  have r := Quartz.bound p k
  unfold NovaCover.weight at r
  have t := cut A i
  have a : 0 < (k+3)*2^(k+1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have u : rate k A.length + A.length = ((k+3)*2^(k+1)+A.length)*A.length := by
    rw [rate,←Nat.succ_mul,show ((k+3)*2^(k+1)-1+A.length).succ =
        (k+3)*2^(k+1)+A.length by omega]
  have v := congrArg (fun l => 2^d*l) u
  dsimp only at t ⊢
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem fourteen : Rule 14 1 0 := by
  intro s g _ n v
  have t := v 2
  have l : rate 2 s < 48*(s+1)+24 :=
    (by decide +kernel : ∀ j : Fin 15, rate 2 j.val < 48*(j.val+1)+24) ⟨_,by omega⟩
  change 48*(s+g)+24 ≤ rate 2 s at t;omega

theorem sixteen : Rule 16 15 1 := by
  intro s g p n v
  by_cases k : s ≤ 14
  · have := fourteen s g p k v;omega
  have t := v 2
  have l : rate 2 s < 48*(s+2)+24 :=
    (by decide +kernel : ∀ j : Fin 17, rate 2 j.val < 48*(j.val+2)+24) ⟨_,by omega⟩
  change 48*(s+g)+24 ≤ rate 2 s at t;omega

theorem rebate (p : FlareCut.Balanced A) (h : Fills A M) (sp : ¬ Sparse A) (k : Nat) :
    6*2^(k+1)*2^d + 2*A.length ≤ rate k A.length + 6*2^(k+1)*M.length + 4 := by
  cases d with
  | zero => exact False.elim (sp fun i => Fin.elim0 i)
  | succ d =>
    obtain ⟨i,w⟩ : ∃ i, ¬((∀ b ∈ A, ∃ v, axis b i=.omitOne v) ∨
        ∃ v, ∀ b ∈ A, axis b i≠.omitOne v) := by
      apply Classical.byContradiction;intro no
      exact sp fun i => Classical.byContradiction (fun y => no ⟨i,y⟩)
    have a : total A (flag i) ≠ 0 := fun y => w (Or.inl (Mint.pairs y))
    have b := Mint.noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at b
    have m : ¬A.length ≤ total A (flag i)+2 := fun y => w (Or.inr (missingSide A i y))
    have q := price p h i k
    let f := total A (flag i)
    change 6*2^(k+1)*2^(d+1)+f*(A.length-f) ≤ _ at q
    have m₁ : 2 ≤ f := by unfold f;omega
    have m₂ : f+3 ≤ A.length := by unfold f;omega
    have u : 2*A.length ≤ f*(A.length-f)+4 := by
      have e : f=2+(f-2) := by omega
      have r : A.length-f=2+(A.length-f-2) := by omega
      have t : f*(A.length-f)=(2+(f-2))*(2+(A.length-f-2)) :=
        Eq.trans (congrArg (fun i => i*(A.length-f)) e) (congrArg (fun i => (2+(f-2))*i) r)
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at t
      omega
    omega

def Bands (T s m : Nat) :=
  (s ≤ 14 → T ≤ s+m) ∧ (s ≤ 16 → T ≤ s+m+1) ∧
  (s ≤ 18 → T ≤ s+m+2) ∧ (s ≤ 21 → T ≤ s+m+3)

theorem bands (p : FlareCut.Balanced A) (h : Fills A M) :
    Bands (2^d) A.length M.length := by
  by_cases sp : Sparse A
  · refine ⟨fun n => ?_,fun n => ?_,fun n => ?_,fun n => by have := Sail.allowance p sp h n;omega⟩
    · have := Quartz.lift fourteen p sp h n;omega
    · have := Quartz.lift sixteen p sp h n;omega
    have := Quartz.lift eighteenRule p sp h n;omega
  have t := rebate p h sp 2
  change 48*2^d + _ ≤ rate 2 _ + 48*M.length + 4 at t
  refine ⟨fun n => ?_,fun n => ?_,fun n => ?_,fun n => ?_⟩
  · have l : rate 2 A.length+4 < 48*(A.length+1)+2*A.length :=
      (by decide +kernel : ∀ j : Fin 15, rate 2 j.val+4 < 48*(j.val+1)+2*j.val) ⟨_,by omega⟩
    omega
  · have l : rate 2 A.length+4 < 48*(A.length+2)+2*A.length :=
      (by decide +kernel : ∀ j : Fin 17, rate 2 j.val+4 < 48*(j.val+2)+2*j.val) ⟨_,by omega⟩
    omega
  · have l : rate 2 A.length+4 < 48*(A.length+3)+2*A.length :=
      (by decide +kernel : ∀ j : Fin 19, rate 2 j.val+4 < 48*(j.val+3)+2*j.val) ⟨_,by omega⟩
    omega
  have r := rebate p h sp 3
  change 96*2^d + _ ≤ rate 3 _ + 96*M.length + 4 at r
  have l : rate 3 A.length+4 < 96*(A.length+4)+2*A.length :=
    (by decide +kernel : ∀ j : Fin 22, rate 3 j.val+4 < 96*(j.val+4)+2*j.val) ⟨_,by omega⟩
  omega

end Ternary.Umbra
