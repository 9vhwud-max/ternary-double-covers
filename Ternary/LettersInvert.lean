import Ternary.Family
import Ternary.LettersThin

/-! Inverting the incidence of a two-letter side recovers all omitted
words from the multiplicities of the active three-dimensional boxes. -/
namespace Ternary.Label.Recovery
open Lower
open scoped Classical

private def yes (i j : F) : Nat := (Side.one i).hit j
private def no (i j : F) : Nat := (Side.omitOne i).hit j

private theorem add3 (L : List P) (π : P → F) (w : P → Nat) :
    total L (fun p => no (π p) 0 * w p) +
    total L (fun p => no (π p) 1 * w p) +
    total L (fun p => no (π p) 2 * w p) = 2 * total L w := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h : no (π p) 0 + no (π p) 1 + no (π p) 2 = 2 :=
      (by decide : ∀ i : F, no i 0 + no i 1 + no i 2 = 2) _
    have hh := congrArg (fun k => k*w p) h
    simp only [total_cons,Nat.add_mul] at hh ⊢
    omega

private theorem compl (L : List P) (π : P → F) (w : P → Nat) (a : F) :
    total L (fun p => no (π p) a * w p) +
    total L (fun p => yes (π p) a * w p) = total L w := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h : no (π p) a + yes (π p) a = 1 :=
      (by decide : ∀ i j : F, no i j + yes i j = 1) _ _
    have hh := congrArg (fun k => k*w p) h
    simp only [total_cons, Nat.add_mul, Nat.one_mul] at hh ⊢
    omega

private theorem invert {L M : List P} (π : P → F) (w : P → Nat)
    (h : ∀ a, total L (fun p => no (π p) a * w p) =
      total M (fun p => no (π p) a * w p)) (a : F) :
    total L (fun p => yes (π p) a * w p) = total M (fun p => yes (π p) a * w p) := by
  have e := add3 L π w
  rw [h 0,h 1,h 2,add3] at e
  have hl := compl L π w a
  have hm := compl M π w a
  rw [h a] at hl
  omega

private def value (x y z : F) (p : P) := no p.1 x * (no p.2.1 y * no p.2.2.1 z)

private theorem recover_n {L M : List P}
    (h : ∀ x y z, total L (value x y z) = total M (value x y z)) (q : P) :
    n L (fun p => p=q) = n M (fun p => p=q) := by
  rcases q with ⟨x,y,z,⟨⟩⟩
  have hx (y z : F) := invert (L:=L) (M:=M) (fun p => p.1)
    (fun p => no p.2.1 y * no p.2.2.1 z) (fun a => h a y z) x
  have hy (z : F) := invert (L:=L) (M:=M) (fun p => p.2.1)
    (fun p => yes p.1 x * no p.2.2.1 z) (fun a => by
      simpa only [Nat.mul_left_comm (yes _ x)] using hx a z) y
  have hz := invert (L:=L) (M:=M) (fun p => p.2.2.1)
    (fun p => yes p.2.1 y * yes p.1 x) (fun a => by
      simpa only [← Nat.mul_assoc,Nat.mul_comm (no _ a)] using hy a) z
  have he : (fun p : P => yes p.2.2.1 z * (yes p.2.1 y * yes p.1 x)) =
      fun p => @ite Nat (p=(x,y,z,())) (Classical.propDecidable _) 1 0 := by
    funext p
    rcases p with ⟨i,j,k,⟨⟩⟩
    simp only [yes, Side.hit]
    change _ = @ite Nat (((i,j,k,()) : F × F × F × Unit) = (x,y,z,())) (Classical.propDecidable _) 1 0
    by_cases h₁ : x=i <;> by_cases h₂ : y=j <;> by_cases h₃ : z=k <;>
      simp [eq_comm,h₁,h₂,h₃]
  rw [he] at hz
  exact hz

private def actives (V W : List R) (a : F) :=
  ((V.filter fun u => u.1 == a).map Prod.snd) ++
  ((W.filter fun u => u.1 != a).map Prod.snd)

private theorem split_tally (U V W : List R) (a x y z : F) :
    tally (tests U V W) (a,x,y,z,()) = tally (U.map thin) (a,x,y,z,()) +
    total (actives V W a) (value x y z) := by
  have hv (V : List R) : tally (V.map thick) (a,x,y,z,()) =
      total ((V.filter fun u => u.1 == a).map Prod.snd) (value x y z) := by
    induction V with
    | nil => rfl
    | cons u V ih =>
      change yes u.1 a * (no u.2.1 x * (no u.2.2.1 y * (no u.2.2.2.1 z * 1))) +
        tally (V.map thick) (a,x,y,z,()) = _
      rw [ih]
      by_cases e : u.1=a <;> simp [e,yes,Side.hit,Ne.symm,value]
  have hw (W : List R) : tally (W.map full) (a,x,y,z,()) =
      total ((W.filter fun u => u.1 != a).map Prod.snd) (value x y z) := by
    induction W with
    | nil => rfl
    | cons u W ih =>
      change no u.1 a * (no u.2.1 x * (no u.2.2.1 y * (no u.2.2.2.1 z * 1))) +
        tally (W.map full) (a,x,y,z,()) = _
      rw [ih]
      by_cases e : u.1=a <;> simp [e,no,Side.hit,Ne.symm,value]
  have app (S T : List (Box 4)) : tally (S++T) (a,x,y,z,()) =
      tally S (a,x,y,z,()) + tally T (a,x,y,z,()) := by simp [tally]
  rw [tests,app,app,hv,hw]
  simp [actives,total]

private theorem n_active (V W : List R) (a : F) (q : P) :
    n (actives V W a) (fun p => p=q) =
    n V (fun u => u.2=q ∧ u.1=a) + n W (fun u => u.2=q ∧ u.1≠a) := by
  have vn (V : List R) :
      n (V.filter fun u => u.1 == a) (fun u => u.2=q) =
      n V (fun u => u.2=q ∧ u.1=a) := by
    induction V with
    | nil => rfl
    | cons u V ih =>
      by_cases e : u.1=a <;> simp [e,ih]
  have wn (W : List R) :
      n (W.filter fun u => u.1 != a) (fun u => u.2=q) =
      n W (fun u => u.2=q ∧ u.1≠a) := by
    induction W with
    | nil => rfl
    | cons u W ih =>
      by_cases e : u.1=a <;> simp [e] at ih ⊢ <;> simp [ih]
  rw [actives,nappend,nmap,nmap,vn,wn]

private theorem perm_sum {L M : List Nat} (h : L.Perm M) : L.sum = M.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem active_counts {U V W : List R} {f g : F → F}
    (h : Double (tests U V W)) (hf : ∀ i j, f i=f j → i=j)
    (hg : ∀ i j, g i=g j → i=j) (hu : U.Perm (diagonals f g)) (a : F) (q : P) :
    n V (fun u => u.2=q ∧ u.1=a) + n W (fun u => u.2=q ∧ u.1≠a) =
    n perms (fun s => permuted f g s = q) := by
  let c : Colour := fun _ => 0
  let T := labels f g c
  have hh : Double (tests (diagonals f g) T T) := family_double f g hf hg c
  have key (x y z : F) :
      total (actives V W a) (value x y z) = total (actives T T a) (value x y z) := by
    have h₁ := h (a,x,y,z,())
    have h₂ := hh (a,x,y,z,())
    rw [split_tally] at h₁ h₂
    have he : tally (U.map thin) (a,x,y,z,()) =
        tally ((diagonals f g).map thin) (a,x,y,z,()) :=
      perm_sum ((hu.map thin).map (fun b => hit (d:=4) b (a,x,y,z,())))
    rw [he] at h₁
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  have hr := recover_n key q
  rw [n_active, n_active] at hr
  have hn := nsplit T (fun u => u.2=q) (fun u => u.1=a)
  exact hr.trans (hn.trans (nmap perms (fun s => (c s,permuted f g s)) (fun u => u.2=q)))

end Ternary.Label.Recovery
