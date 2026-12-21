import Ternary.JunctionSite
import Ternary.HubExTotals

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {K : Window d → Nat}

theorem witness (h : Double L) (w : Five L) (m : L.length ≤ 2^d) :
    ∃ K x i u, Island L K (put x i u) i ∧ sumI (component L i) = 5 ∧
      census 1 1 K ≤ 1024 ∧ K x = 1 ∧ Hub L x ∧ bill L x ≠ 0 ∧ Red L i x ∧ pure L i (put x i u) ∧
      3*subtotal K (single L) + 105*subtotal K (surplusMark L) +
        60*subtotal K (high L) + 5*subtotal K (spare L) < 5*subtotal K (bill L) ∧
      1980*census 1 1 K + 3421*subtotal K (single L) + 15840*subtotal K (surplusMark L) +
        4290*subtotal K (lateHole L) < 72*subtotal K (load L) ∧
      11*census 1 1 K + 88*subtotal K (surplusMark L) < 24*subtotal K (near L) := by
  let f (x) := 180*count L x + 30*lateHole L x
  let g (x) := 180 + 37*single L x
  have bad : census 1 1 f < census 1 1 g := by
    have := compulsory h
    have := second h w
    have j := Nat.mul_le_mul_left (2^d) m
    rw [←Nat.mul_pow,show 2*2=4 by rfl] at j
    simp only [f,g,census_add,census_mul,census_count,census_const,show 1+3*1=4 by rfl]
    omega
  obtain ⟨K,b,cl,loss,path⟩ := minimal f g bad L
  have lossK : 180*subtotal K (count L) + 30*subtotal K (lateHole L) <
      180*census 1 1 K + 37*subtotal K (single L) := by
    simp only [f,g,Nat.mul_add,Nat.mul_left_comm (K _) 180,Nat.mul_left_comm (K _) 30,
      Nat.mul_left_comm (K _) 37,Nat.mul_comm (K _) 180,census_add,census_mul] at loss
    exact loss
  have r := localNet h w cl
  have s := local840 h w cl
  obtain ⟨x,n,j⟩ : ∃ x, K x ≠ 0 ∧ bill L x ≠ 0 := by
    apply Classical.byContradiction;intro no
    have t (x) : K x * bill L x = 0 := by
      by_cases k : K x = 0
      · simp [k]
      simp [show bill L x = 0 from Classical.byContradiction (fun e => no ⟨x,k,e⟩)]
    have z : subtotal K (bill L) = 0 := by simp [subtotal,t,census_const]
    omega
  have hub := (branches j).1
  obtain ⟨i,u,o,p,sz⟩ := anchor w hub
  have z : K (put x i u) = 1 := by rw [cl x i (active o.1) u];have := b x; omega
  have fix (y) (t : K y ≠ 0) :=
    (fixed_outside p.1.1 (path (put x i u) y (by omega) t)).1
  have hs := size_bound _ _ _ b fix
  have loc : Island L K (put x i u) i :=
    ⟨b,cl,z,p.1.2.1,p.1.1,fun y => path _ y (by omega),fix,hs⟩
  have upper : subtotal K (load L) ≤ 60 * subtotal K (near L) := by
    have t := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (bound w x).1)
    simp only [Nat.mul_left_comm (K _) 60,census_mul] at t
    exact t
  rw [sz] at hs
  exact ⟨K,x,i,u,loc,sz,hs,by have := b x;omega,hub,j,o,p,by omega,by omega,by omega⟩


/-- The old joint obstruction is genuine, but the high-base refund
alone clears the explicit 310-window island by at least 120 units. -/
theorem ex_paid :
    subtotal HubEx.K (bill HubEx.L) + 120 ≤
        12*subtotal HubEx.K (high HubEx.L) ∧
    36*census 1 1 HubEx.K + 120 ≤ 36*subtotal HubEx.K (count HubEx.L) +
        6*subtotal HubEx.K (lateHole HubEx.L) := by
  have a : 40 ≤ subtotal HubEx.K (high HubEx.L) := HubEx.high_count
  have e := HubEx.excess
  have b := below HubEx.L HubEx.K
  have j := localNet HubEx.double HubEx.cap HubEx.closed
  omega

end Ternary.Active.Refine.Foot.Offset.Front.Junction
