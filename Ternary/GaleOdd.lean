import Ternary.GaleSib

/-! A small mask trace must leave a residue-two ordinary signal. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 1800000

private theorem oddSum {d : Nat} (y : Window d) (f : Point d → Nat)
    (e : ∀ t, f t % 2 = 1) : mass y f % 2 = 1 := by
  induction d with
  | zero => exact e ()
  | succ d ih =>
    have a (i : I) := ih y.2 (fun t => f (i,t)) (fun t => e _)
    have := a 0;have := a 1;have := a 2
    cases c : y.1 with
    | none => simp only [mass,c];omega
    | some i => simp only [mass,c];exact a i

variable {d : Nat} {A M : List (Box (d+3))}

def front (b : Box (d+3)) : Box 3 := (first b,second b,third b,())

private theorem ext (x : Window d) (y : Window 3) (M : List (Box (d+3))) :
    mass y (fun t => tr M x t.1 t.2.1 t.2.2.1) % 2 ≤
      total M (fun b => (tailVol x b % 2) * (vol y (front b) % 2)) := by
  induction M with
  | nil =>
    have e := mass_mul y 0 (fun _ => 1)
    simp [tr,arr] at e ⊢
    rw [e]
  | cons b M ih =>
    have e (t : Point 3) : tr (b::M) x t.1 t.2.1 t.2.2.1 =
        tailVol x b * hit (front b) t + tr M x t.1 t.2.1 t.2.2.1 := by
      simp only [tr,arr,total_cons,hit,front,Nat.mul_one]
      ac_rfl
    rw [funext e,mass_add,mass_mul,mass_hit,total_cons]
    rw [Nat.add_mod,Nat.mul_mod]
    omega

theorem signal (h : Mixed A M) (x : Window d) (u : data x M < 8) :
    ∃ i j k, tr A x i j k % 4 = 2 := by
  apply Classical.byContradiction;intro n
  have e (t : Point 3) : tr M x t.1 t.2.1 t.2.2.1 % 2 = 1 := by
    have a : (tr A x t.1 t.2.1 t.2.2.1 + 2*tr M x t.1 t.2.1 t.2.2.1)%4 = 2 :=
      rows h x _ _ _
    have b : tr A x t.1 t.2.1 t.2.2.1 % 4 ≠ 2 := fun q => n ⟨_,_,_,q⟩
    omega
  have b (y : Window 3) := ext x y M
  have a (y : Window 3) := show 1 ≤ total M (fun b => (tailVol x b % 2) * (vol y (front b) % 2)) by rw [←oddSum y _ e];exact b y
  have c := census_mono 1 1 a
  have t (L : List (Box (d+3))) :
      census 1 1 (fun y : Window 3 => total L (fun b =>
        (tailVol x b % 2) * (vol y (front b) % 2))) = 8*data x L := by
    unfold data marked
    induction L with
    | nil => simp [census_const]
    | cons b L ih =>
      have w : census 1 1 (fun y => vol y (front b)%2) = 8 := odd_count (front b)
      simp only [total_cons,census_add,census_mul,w,ih,Nat.mul_add]
      ac_rfl
  rw [census_const,t] at c
  omega

end Ternary.Gale
