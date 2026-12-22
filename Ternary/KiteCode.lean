import Ternary.KiteIncidence

/-! A ternary distance inequality inside one common window. -/
namespace Ternary.Kite
open Active Active.Refine Lower Chart SupportCode Beacon DawnMix
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2600000
variable {d : Nat} {α : Type}

def color : Side → Fin 3
  | .one i | .omitOne i => i

theorem different (x : Cut) (s t : Side)
    (a : overlap x s %2 = 1) (b : overlap x t %2 = 1) :
    (if s=t then 0 else 1 : Nat) = if color s=color t then 0 else 1 := by
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j =>
          cases x with
          | none => revert i j;decide
          | some k => revert i j k;decide

private def bit (u v : Fin 3) := if u=v then 1 else 0

private theorem sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with le|le
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le;grind
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le;grind

private theorem freq (L : List α) (v : α → Fin 3) :
    3*total L (fun b => total L (fun c => if v b=v c then 0 else 1)) ≤
    2*L.length*L.length := by
  let f := fun i b => bit i (v b)
  let a := total L (f 0)
  let b := total L (f 1)
  let c := total L (f 2)
  have eq (p q : Fin 3) : (if p=q then 0 else 1) + bit 0 p*bit 0 q +
      bit 1 p*bit 1 q + bit 2 p*bit 2 q = 1 := by revert p q;decide
  have r (x : α) : total L (fun y => if v x=v y then 0 else 1) +
      a*f 0 x + b*f 1 x + c*f 2 x = L.length := by
    have e := congrArg (total L) (funext (fun y => eq (v x) (v y)))
    rw [total_plus,total_plus,total_plus,total_scale,total_scale,total_scale,
      total_const,Nat.one_mul] at e
    rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm c];exact e
  have g := congrArg (total L) (funext r)
  rw [total_plus,total_plus,total_plus,total_scale,total_scale,total_scale,total_const] at g
  have t : a+b+c=L.length := by
    have l (i : Fin 3) : bit 0 i + bit 1 i + bit 2 i = 1 := by revert i;decide
    have h := congrArg (total L) (funext (fun x => l (v x)))
    rw [total_plus,total_plus,total_const,Nat.one_mul] at h
    exact h
  have := congrArg (fun m => m*m) t
  have := sq a b;have := sq b c;have := sq a c
  grind

theorem columns (L : List α) (B : α → Box d) (x : Window d)
    (p : ∀ b ∈ L, oddHit x (B b) = 1) :
    3*total L (fun b => total L (fun c => dist (B b) (B c))) ≤
    2*d*L.length*L.length := by
  induction d with
  | zero =>
    have f (u v : Box 0) : dist u v = 0 := rfl
    simp [f,total_const]
  | succ n ih =>
    have t (b) (m : b ∈ L) :
        overlap x.1 (B b).1%2=1 ∧ oddHit x.2 (B b).2=1 := by
      have e := p b m
      unfold oddHit at *
      rw [vol,Nat.mul_mod] at e
      by_cases a : overlap x.1 (B b).1%2=0
      · rw [a,Nat.zero_mul] at e;contradiction
      rw [show overlap x.1 (B b).1%2=1 by omega,Nat.one_mul] at e
      exact ⟨by omega,by omega⟩
    let v := fun b => color (B b).1
    have a := ih (fun b => (B b).2) x.2 (fun b m => (t b m).2)
    have b := freq L v
    have j : total L (fun b => total L (fun c => dist (B b) (B c))) ≤
        total L (fun b => total L (fun c =>
          (if v b=v c then 0 else 1) + dist (B b).2 (B c).2)) := by
      apply total_le;intro y hy
      apply total_le;intro z hz
      change (if (B y).1=(B z).1 then 0 else 1) + dist (B y).2 (B z).2 ≤ _
      rw [different x.1 _ _ (t y hy).1 (t z hz).1];exact Nat.le_refl _
    simp only [total_plus] at j
    grind

private theorem rowMin {L : List α} (n : L.Nodup) (B : α → Box d) (b : α) (r : Nat)
    (p : ∀ c ∈ L, b ≠ c → r ≤ dist (B b) (B c)) :
    r*L.length ≤ total L (fun c => dist (B b) (B c)) + r := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons,Nat.mul_succ,total_cons]
    have z := List.nodup_cons.mp n
    by_cases e : b = a
    · subst a
      have q := total_le L (fun _ => r) (fun c => dist (B b) (B c)) (fun c u =>
        p c (List.mem_cons_of_mem _ u) (fun h => z.1 (h.symm ▸ u)))
      rw [total_const] at q;omega
    have := ih z.2 (fun c u => p c (List.mem_cons_of_mem _ u))
    have := p a List.mem_cons_self e
    omega

theorem plotkin {L : List α} (n : L.Nodup) (B : α → Box d) (x : Window d)
    (p : ∀ b ∈ L, oddHit x (B b) = 1) {r : Nat}
    (gap : ∀ b ∈ L, ∀ c ∈ L, b ≠ c → r ≤ dist (B b) (B c)) :
    3*r*L.length ≤ 2*d*L.length + 3*r := by
  have s := total_le L _ _ (fun b m => rowMin n B b r (gap b m))
  rw [total_const,total_plus,total_const] at s
  have q := columns L B x p
  by_cases l : 0 < L.length
  · apply Nat.le_of_mul_le_mul_right _ l;grind
  rw [show L.length=0 by omega];omega

end Ternary.Kite
