import Ternary.OuterPayBudget

/-! Retaining the *actual* credit of an arbitrary certified closed subregion. -/
namespace Ternary.Active.Refine.Foot.Offset.OuterPay
open Chart Lower Corner Cascade RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

noncomputable def balance (L : List (Box d)) :=
  15*census 1 1 (rest L) + 2*surplus L + 2*subtotal (rest L) (thinMass L)

theorem exterior_cut (h : Double L) (cl : ClosedOn L K)
    (sub : ∀ x, K x ≤ rest L x) :
    120*census 1 1 K + 40*subtotal K (single L) + subtotal K (thinMass L) ≤
      120*subtotal K (count L) := by
  let f (x) := 120*(K x * count L x)
  let g (x) := 120*K x + 40*(K x * single L x) + (K x * thinMass L x)
  suffices census 1 1 g ≤ census 1 1 f by
    simp only [g,f,census_add,census_mul] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨M,b,c,q,p⟩ := minimal f g bad L
  obtain ⟨x,m,t⟩ : ∃ x, M x ≠ 0 ∧ K x ≠ 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_lt_of_le _ q; apply census_mono
    intro y
    by_cases v : M y = 0
    · simp [v]
    have e : K y = 0 := Classical.byContradiction fun w => no ⟨y,v,w⟩
    simp [g,f,e]
  have k : K x = 1 := by have := sub x; unfold rest Cascade.outside at this; omega
  have fwd (y) (u : Walk L x y) : K y = K x := by
    induction u with
    | here => rfl
    | step _ s v ih => exact (cl _ _ s v).trans ih
  have mk (y) : M y * K y = M y := by
    by_cases a : M y = 0
    · simp [a]
    rw [fwd _ (p x y m a),k,Nat.mul_one]
  have lossM : loss L M := by
    have eq (y n z) : M y * (n * (K y * z)) = n * (M y * z) := by
      rw [Nat.mul_left_comm (M y) n,←Nat.mul_assoc (M y),mk]
    simp only [f,g,Nat.mul_add,eq,←Nat.mul_assoc (M _) (K _),mk,
      Nat.mul_left_comm (M _) 120,census_add,census_mul] at q
    exact q
  obtain ⟨a,v,z⟩ : ∃ y, M y ≠ 0 ∧ count L y = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_lt_of_le _ lossM
    have r (y : Window d) : 120*M y + 40*(M y * single L y) + M y*thinMass L y ≤
        120*(M y * count L y) := by
      by_cases e : M y = 0
      · simp [e]
      have f : count L y ≠ 0 := fun t => no ⟨y,e,t⟩
      have a : count L y % 4 + 2*carry L y = 2 := carry_formula h y
      have := thin L y
      have : single L y ≤ 1 := by unfold single; split <;> omega
      simp only [show M y = 1 by have := b y; omega,Nat.one_mul]
      omega
    have := census_mono 1 1 r
    simp only [census_add,census_mul] at this
    exact this
  obtain ⟨i,e⟩ := live_at h z
  have fix (y) (v' : M y ≠ 0) := (fixed_outside e (p a y v v')).1
  have island : Island L M a i := ⟨b,c,by have := b a;omega,z,e,fun y => p a y v,
    fix,size_bound _ _ _ b fix⟩
  have := sub x
  rw [rest,Cascade.outside,needy_mem island lossM m] at this
  omega

theorem retained (h : Double L) (w : Five L) (cl : ClosedOn L K) (ok : Good L K)
    (bin : ∀ x, K x ≤ 1) :
    240*subtotal K (count L) ≤
      225*census 1 1 K + 80*subtotal K (single L) + balance L := by
  let R := rest L
  let J := fun x => R x - K x
  have c : ClosedOn L J := by
    intro y j s v
    simp only [J,R,rest,Cascade.outside,needy_closed L y j s,cl _ _ s]
  have q := exterior_cut h c (fun x => Nat.sub_le _ _)
  have comb (x) : K x + J x = R x := by
    apply Nat.add_sub_of_le
    by_cases k : K x = 0
    · simp [k]
    exact Nat.le_trans (bin _) (Nat.le_of_eq (exterior h w cl ok k).symm)
  have join (g : Window d → Nat) : subtotal K g + subtotal J g = subtotal R g := by
    simp only [subtotal,←census_add,←Nat.add_mul,comb]
  have f := join (count L)
  have s := join (single L)
  have t : census 1 1 K + census 1 1 J = census 1 1 R := by rw [←census_add,funext comb]
  have u : 120*subtotal R (count L) ≤
      120*census 1 1 R + 40*subtotal R (single L) + subtotal R (thinMass L) + surplus L := by
    unfold R rest surplus due;omega
  unfold balance
  unfold R at *
  omega

theorem lower (h : Double L) (w : Five L) (cl : ClosedOn L K) (ok : Good L K)
    (bin : ∀ x, K x ≤ 1) :
    33*census 1 1 K + 142*subtotal K (free L) + 80*subtotal K (surplusMark L) ≤ balance L := by
  have := retained h w cl ok bin
  have := region h w cl ok
  omega

end Ternary.Active.Refine.Foot.Offset.OuterPay
