import Ternary.LimeProfile
import Ternary.LimeHueBase

/-! A free bit on an all-pair axis requires two marks at each fixed letter. -/
namespace Ternary.MintJoint
open Lower Chart DawnMix CometInd CometCore HaloAxis KiteFace Active SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2200000
variable {d : Nat} {A : List (Box (d+1))}

private theorem contained (A : List (Box (d+1))) (i : Fin (d+1)) (v w : Fin 3)
    (e : v ≠ w) (x : Window d) :
    K (hue A i w) i x ≤ count (restrictList A i v) x := by
  unfold count
  rw [restrict_total]
  induction A with
  | nil => exact Nat.le_refl _
  | cons b A ih =>
    by_cases k : axis b i = .omitOne w
    · simp only [hue,List.filter_cons,k,beq_self_eq_true,ite_true,
        total_cons,K,Side.hit,ite_eq_right e,Nat.one_mul,oddHit,traceAt] at ih ⊢
      omega
    simp [hue,k,K] at ih ⊢
    omega

theorem paid (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1))
    (p : ∀ b ∈ A, ∃ w, axis b i = .omitOne w) (v : Fin 3) (x : Window d) :
    2*bit A (KiteFace.star i x) ≤ count (restrictList A i v) x := by
  obtain ⟨w,e⟩ : ∃ w, v ≠ w := by revert v;decide
  have k : K (hue A i w) i x %2 = score (hue A i w) i x %2 := totalMod _ _
  obtain ⟨u,t⟩ := counts3 i p w x
  have a := FlareCut.evenTotal (LimeProfile.fixed h i w) x
  have b := FlareCut.evenTotal (LimeProfile.fixed h i v) x
  have c : count (restrictList A i v) x %2 = total (restrictList A i v) (vol x) %2 :=
    totalMod _ _
  have := contained A i v w e x
  unfold bit;omega

theorem noStar (i : Fin (d+1)) (p : ∀ b ∈ A, ∃ w, axis b i = .omitOne w)
    (x : Window d) : count A (KiteFace.star i x) = 0 := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    obtain ⟨u,e⟩ := p b List.mem_cons_self
    have k : size (.omitOne u)=2 := by clear e;revert u;decide
    have a := ih (fun c m => p c (List.mem_cons_of_mem _ m))
    unfold count at *
    rw [total_cons,oddHit,KiteFace.free,e,k,a];omega

theorem across (A : List (Box (d+2))) (i : Fin (d+2)) (j : Fin (d+1)) (x : Window d) :
    let z := fun u => total A (vol (KiteFace.star i (extendAt x j u)))
    z none = z (some 0) + z (some 1) + z (some 2) := by
  dsimp only
  simp only [←total_plus]
  apply congrArg (total A)
  funext b
  rw [show extendAt x j none = KiteFace.star j x from rfl]
  simp only [KiteFace.free,LimeHue.fixedVol,Nat.add_mul,Nat.mul_add,size,tri]

end Ternary.MintJoint
