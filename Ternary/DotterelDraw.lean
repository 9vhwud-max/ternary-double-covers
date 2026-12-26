import Ternary.CormorantSharp

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! Moment inequalities for finite sums on a counted support. -/

section
section
theorem sorted_pairs (a b c d : Nat) (h : a≤b) (g : c≤d) : a*d+b*c ≤ c*a+d*b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le g
  have : 0≤u*v := Nat.zero_le _
  grind

theorem rearrange (a b j : Nat) : a*b^j+b*a^j≤a^(j+1)+b^(j+1) := by
  rw [Nat.pow_succ,Nat.pow_succ]
  rcases Nat.le_total a b with h | h
  · exact sorted_pairs _ _ _ _ h (Nat.pow_le_pow_left h j)
  · rw [Nat.add_comm,Nat.add_comm (a^j*a)]
    exact sorted_pairs _ _ _ _ h (Nat.pow_le_pow_left h j)

variable (p : Measure α)

theorem step_moment (f u : α → Nat) (hs : ∀ x, 0<f x → 1≤u x)
    (j : Nat) (hj : 0<j) :
    p.sum f * p.sum (fun x => f x ^ j) ≤
      p.sum u * p.sum (fun x => f x ^ (j+1)) := by
  have one (x y : α) :
      f x*f y^j + f x^j*f y ≤ u x*f y^(j+1) + f x^(j+1)*u y := by
    by_cases hx : f x=0
    · simp [hx,Nat.zero_pow hj]
    by_cases hy : f y=0
    · simp [hy,Nat.zero_pow hj]
    have t := rearrange (f x) (f y) j
    rw [Nat.mul_comm (f x^j)]
    exact Nat.le_trans t (by
      have t₁ := Nat.mul_le_mul_right (f y^(j+1)) (hs x (Nat.pos_of_ne_zero hx))
      have t₂ := Nat.mul_le_mul_left (f x^(j+1)) (hs y (Nat.pos_of_ne_zero hy))
      rw [Nat.one_mul] at t₁
      rw [Nat.mul_one] at t₂
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add t₁ t₂))
  have e := p.mono fun i => p.mono (one i)
  simp only [p.add,p.mul,p.right] at e
  rw [Nat.mul_comm (p.sum (fun i => f i^j)),
      Nat.mul_comm (p.sum (fun i => f i^(j+1)))] at e
  omega

/-- Jensen on a counted support, without dividing by its mass. -/
theorem moment (f u : α → Nat) (hs : ∀ x, 0<f x → 1≤u x)
    {j : Nat} (hj : 0<j) :
    p.sum u*(p.sum f)^j ≤ (p.sum u)^j*p.sum (fun x => f x^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · simp [z]
    have h := ih (Nat.pos_of_ne_zero z)
    have a := step_moment p f u hs j (Nat.pos_of_ne_zero z)
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.mul_assoc,Nat.mul_comm (p.sum (fun x => f x^j)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ a

theorem cross (x y a b u v : Nat) (hx : x*x≤a*u) (hy : y*y≤b*v) :
    2*1*x*y ≤ a*v+u*b := by
  have h := Nat.mul_le_mul hx hy
  have e := Brant.sq_amgm (a*v) (u*b)
  by_cases s : 2*1*x*y ≤ a*v+u*b
  · exact s
  have t := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge s)
  grind
end
end

/-! Uniform sampling, regrouping rows, and total counts. -/

section
section
def pool (X : List α) : Measure α :=
  ⟨total X,fun h => total_le X _ _ (fun x _ => h x),total_plus X,
    fun a f => total_scale X f a⟩

theorem pool_moment (X : List α) (f : α → Nat) (hk : 0<k) :
    X.length * (total X f)^k ≤ X.length^k * total X (fun x => f x^k) := by
  have h := moment (pool X) f (fun _ => 1) (fun _ _ => Nat.le_refl _) hk
  simpa only [pool,total_const,Nat.one_mul] using h

theorem scale_back (X : List α) (f : α → Nat) (a : Nat) :
    total X (fun x => f x*a)=total X f*a := (pool X).right f a

theorem transpose (X : List α) (Y : List β) (f : α → β → Nat) :
    total X (fun x => total Y (f x))=total Y (fun y => total X (fun x => f x y)) := by
  induction X with
  | nil => simp [total_const]
  | cons x X ih => simp only [total_cons,total_plus,ih]

theorem equal_on (X : List α) {f g : α → Nat} (h : ∀ x ∈ X, f x=g x) :
    total X f=total X g :=
  Nat.le_antisymm (total_le X f g (fun x hx => Nat.le_of_eq (h x hx)))
    (total_le X g f (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem map_sum (X : List α) (f : α → β) (g : β → Nat) :
    total (X.map f) g=total X (fun x => g (f x)) := by
  induction X <;> simp [*]

theorem append_sum (X Y : List α) (g : α → Nat) :
    total (X++Y) g=total X g+total Y g := by
  induction X <;> simp [*,Nat.add_assoc]

theorem product_sum (X : List α) (Y : List β) (f : α × β → Nat) :
    total (product X Y) f=total X (fun x => total Y (fun y => f (x,y))) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change total ((Y.map fun y => (x,y)) ++ product X Y) f=_
    rw [append_sum,map_sum,ih,total_cons]

theorem tally_sum (X : List α) (f : α → Weight d) :
    Brant.tally (fun y => total X (fun x => f x y))=total X (fun x => Brant.tally (f x)) := by
  induction X with
  | nil => simp [Brant.tally,census_const]
  | cons a X ih => simp only [total_cons,tally_add,ih]

/-- Sampling with replacement. -/
def sample (n : Nat) (X : List α) := paths (List.replicate n X)

theorem sample_rows (n : Nat) (X : List α) :
    Rows X.length (List.replicate n X) := by
  intro v hv
  rw [(List.mem_replicate.mp hv).2]

theorem sample_card (n : Nat) (X : List α) :
    (sample n X).length=X.length^n := by
  rw [sample,(sample_rows n X).vol,List.length_replicate]

theorem sample_head (n : Nat) (X : List α) :
    sample (n+1) X = (product X (sample n X)).map (fun p => p.1::p.2) := by
  rw [sample,List.replicate_succ,paths]; rfl

theorem sample_sum (n : Nat) (X : List α) (f : List α → Nat) :
    total (sample (n+1) X) f=total X (fun i => total (sample n X) (fun t => f (i::t))) := by
  rw [sample_head,map_sum,product_sum]

theorem sample_empty (X : List α) : sample 0 X=[[]] := rfl

theorem sample_push {t : List α} {X : List α} (h : t ∈ sample (n+1) X) :
    ∃ i ∈ X, ∃ s ∈ sample n X, t=i::s := by
  rw [sample,List.replicate_succ] at h
  exact paths_cons.mp h

theorem sample_len {t : List α} {X : List α} (h : t ∈ sample n X) : t.length=n := by
  induction n generalizing t with
  | zero => simp [sample_empty] at h; simp [h]
  | succ n ih =>
    obtain ⟨i,_,s,hs,rfl⟩ := sample_push h
    rw [List.length_cons,ih hs]

theorem sample_sub {t : List α} {X : List α} (h : t ∈ sample n X) : t ⊆ X := by
  induction n generalizing t with
  | zero => simp [sample_empty] at h; simp [h]
  | succ n ih =>
    obtain ⟨i,hi,s,hs,rfl⟩ := sample_push h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hi
    · exact ih hs ha

theorem sample_wide {A : List (List α)} {X : List α}
    (h : A ∈ sample r (sample q X)) : Rows q A :=
  fun _ ht => sample_len (sample_sub h ht)

theorem sample_join (X : List α) (g : List α → Nat) (k n : Nat) :
    total (sample k X) (fun x => total (sample n X) (fun t => g (x++t))) =
    total (sample (k+n) X) g := by
  induction k generalizing g with
  | zero => simp [sample_empty]
  | succ k ih =>
    rw [sample_sum,Nat.succ_add,sample_sum]
    exact equal_on X (fun a _ => ih (fun t => g (a::t)))

theorem flatten_sum (X : List α) (g : List α → Nat) (r q : Nat) :
    total (sample r (sample q X)) (fun A => g A.flatten) =
    total (sample (q*r) X) g := by
  induction r generalizing g with
  | zero => simp [sample_empty]
  | succ r ih =>
    rw [sample_sum,Nat.mul_succ,Nat.add_comm,←sample_join]
    exact equal_on _ (fun t _ => ih (fun s => g (t++s)))
end
end

end Ternary.Dotterel
