import Ternary.ContactGainRebate
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem aggregate (h : Double L) (w : Five L) : 4*holes L ≤ 91*unused L + 170*census 1 1 (rebate L) := by
  rw [←total_spare,holes,←census_mul,←census_mul,←census_mul,←census_add]
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro y
    by_cases n : K y = 0
    · simp [n]
    have m : count L y ≠ 0 := fun e => no ⟨y,n,e⟩
    simp [emptyAt,m]
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := island_gain h w s
  simp only [Nat.mul_add,Nat.mul_left_comm _ 91,Nat.mul_left_comm _ 170,Nat.mul_left_comm _ 4,census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e


theorem refined (h : Double L) (w : Five L) :
    163932 * 2^d + 1001 * Lower.total L thinFee < 180246 * L.length := by
  have r := aggregate h w
  have late_z : census 1 1 (late L) = census 1 1 (fun x => emptyAt L x * late L x) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold emptyAt occupied; split <;> simp
  unfold rebate at r
  rw [census_add,census_add] at r
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
  have q : 36*holes L ≤ 819*unused L + 1530*census 1 1 (multiple L) +
      3400*census 1 1 (single L) := by omega
  have s := strengthened h w
  have y := compensation h w
  have j := pure_budget L
  have v := five_balance h w
  have p := compulsory h
  obtain ⟨e,m⟩ := Dispatch.mass h
  have n : 10800*4^d + 2332*census 1 1 (single L) + 720*census 1 1 (multiple L) +
      198*unused L ≤ 11880*(2^d*L.length) := by unfold unused; omega
  have cost : 10800*4^d + 836*census 1 1 (single L) + 720*census 1 1 (multiple L) +
      198*unused L + 66*(2^d*Lower.total L thinFee) ≤ 11880*(2^d*L.length) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_left_comm (2^d),Nat.mul_left_comm (2^d)]
  omega

theorem uniform (h : Double L) (w : Five L) : 27322 * 2^d < 30041 * L.length := by
  have := refined h w; omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
