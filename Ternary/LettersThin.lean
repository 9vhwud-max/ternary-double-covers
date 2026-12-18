import Ternary.LettersCounts

/-! Plane congruences and line parity determine the nine thin boxes.
Counts are taken in the original list: fixing the distinguished letter
simply omits one of the three colours. -/
namespace Ternary.Label.Recovery
open Lower
open scoped Classical

def X (u : R) : F := u.2.1
def Y (u : R) : F := u.2.2.1
def Z (u : R) : F := u.2.2.2.1

def tests (U V W : List R) := U.map thin ++ (V.map thick ++ W.map full)

private theorem add_total {α} (L M : List α) (f : α → Nat) :
    total (L ++ M) f = total L f + total M f := by
  simp [total]

private theorem map_total {α β} (L : List α) (g : α → β) (f : β → Nat) :
    total (L.map g) f = total L (fun u => f (g u)) := by
  simp [total, Function.comp_def]

private theorem multiple (L : List R) (q : Nat) (f : R → Nat)
    (h : ∀ x, f x % q = 0) : total L f % q = 0 := by
  induction L with
  | nil => simp
  | cons x L ih => rw [total_cons, Nat.add_mod, ih, h]; simp

private def tailBox (u : R) : Box 3 :=
  (.omitOne (X u), .omitOne (Y u), .omitOne (Z u), ())

private def pointBox (u : R) : Box 3 :=
  (.one (X u), .one (Y u), .one (Z u), ())

variable {U V W : List R}

private theorem reduce (h : Double (tests U V W)) (w : Window 3) (q : Nat)
    (hq : q=2 ∨ q=4) (p : R → Prop)
    (one : ∀ u, vol w (pointBox u) = if p u then 1 else 0)
    (two : ∀ u, vol w (tailBox u) % q = 0) (a : F) :
    n U (fun u => p u ∧ u.1 ≠ a) % q = 2 % q := by
  let c : Window 4 := (some a,w)
  have hv := double_mod h c
  rw [tests, add_total, add_total, map_total, map_total, map_total] at hv
  have hi : (fun u => vol c (thin u)) =
      fun u => @ite Nat (p u ∧ u.1 ≠ a) (Classical.propDecidable _) 1 0 := by
    funext u
    change (Side.omitOne u.1).hit a * vol w (pointBox u) = _
    rw [one, Side.hit]
    grind
  have hs (s : Side) (u : R) : (s.hit a * vol w (tailBox u)) % q = 0 := by
    rw [Nat.mul_mod, two]; simp
  have ht : total V (fun u => vol c (thick u)) % q = 0 :=
    multiple _ _ _ (fun u => hs (.one u.1) u)
  have hf : total W (fun u => vol c (full u)) % q = 0 :=
    multiple _ _ _ (fun u => hs (.omitOne u.1) u)
  rw [hi] at hv
  have aux (x y z : Nat) (hk : (x+(y+z))%4 = 2) (hb : y%q=0) (hc : z%q=0) :
      x%q = 2%q := by
    have hq4 : q ∣ 4 := by rcases hq with rfl|rfl <;> decide
    rw [← hk, Nat.mod_mod_of_dvd _ hq4, Nat.add_mod, Nat.add_mod y, hb, hc]; simp
  exact aux _ _ _ hv ht hf

@[simp] private theorem vol_one (x : F) : overlap none (.one x) = 1 := by
  revert x; decide

@[simp] private theorem vol_two (x : F) : overlap none (.omitOne x) = 2 := by
  revert x; decide

private theorem plane (h : Double (tests U V W)) (t : R → F)
    (ht : t=X ∨ t=Y ∨ t=Z) (x a : F) :
    2 ≤ n U (fun u => t u = x ∧ u.1 ≠ a) := by
  have aux (w : Window 3)
      (one : ∀ u, vol w (pointBox u) = @ite Nat (t u = x) (Classical.propDecidable _) 1 0)
      (two : ∀ u, vol w (tailBox u) % 4 = 0) :
      2 ≤ n U (fun u => t u = x ∧ u.1 ≠ a) := by
    have := reduce h w 4 (Or.inr rfl) (fun u => t u = x) one two a
    omega
  rcases ht with rfl|rfl|rfl
  case' inl => apply aux (some x,none,none,())
  case' inr.inl => apply aux (none,some x,none,())
  case' inr.inr => apply aux (none,none,some x,())
  all_goals
    intro u
    simp only [pointBox,tailBox,vol,vol_one,vol_two, Nat.mul_one, Nat.one_mul]
    simp only [overlap, Side.hit]
    grind

private theorem line (h : Double (tests U V W)) (t : R → F)
    (ht : t=Y ∨ t=Z) (x y a : F) :
    n U (fun u => (X u = x ∧ t u = y) ∧ u.1 ≠ a) % 2 = 0 := by
  rcases ht with rfl|rfl
  case' inl => apply reduce h (some x,some y,none,()) 2 (Or.inl rfl) (fun u => X u=x ∧ Y u=y) _ _ a
  case' inr => apply reduce h (some x,none,some y,()) 2 (Or.inl rfl) (fun u => X u=x ∧ Z u=y) _ _ a
  all_goals
    intro u
    simp only [pointBox,tailBox,vol,vol_one,vol_two, Nat.mul_one, Nat.one_mul]
    simp only [overlap, Side.hit]
    grind

private theorem three (hu : U.length = 9) (h : Double (tests U V W))
    (t : R → F) (ht : t=X ∨ t=Y ∨ t=Z) (x : F) :
    n U (fun u => t u=x) = 3 := by
  have lo (v : F) : 3 ≤ n U (fun u => t u=v) := by
    have h₀ := plane h t ht v 0
    have h₁ := plane h t ht v 1
    have h₂ := plane h t ht v 2
    have hh := ntri U (fun u => t u=v) Prod.fst
    omega
  have ha := nall U t
  have h₀ := lo 0
  have h₁ := lo 1
  have h₂ := lo 2
  rcases (by decide : ∀ v : F, v=0 ∨ v=1 ∨ v=2) x with rfl|rfl|rfl <;> omega

private theorem repeated (hu : U.length = 9) (h : Double (tests U V W))
    (t : R → F) (ht : t=Y ∨ t=Z) {u v : R} (hu' : u ∈ U) (hv' : v ∈ U)
    (he : X u = X v) : t u = t v := by
  let p (y : F) (b : R) := X b = X v ∧ t b = y
  have two (y : F) (hy : ∃ b ∈ U, p y b) : 2 ≤ n U (p y) := by
    obtain ⟨b,hb,hp⟩ := hy
    obtain ⟨a,ha⟩ := (by decide : ∀ i : F, ∃ a : F, i ≠ a) b.1
    have hn' : 0 < n U (fun w => p y w ∧ w.1 ≠ a) := npos.mpr ⟨b,hb,hp,ha⟩
    have ho : n U (fun w => p y w ∧ w.1 ≠ a) % 2 = 0 := line h t ht (X v) y a
    have hs := nsplit U (p y) (fun w => w.1=a)
    unfold Ne at hn' ho
    omega
  apply Classical.byContradiction
  intro hn
  have hx := nboth (L := U) (p := p (t u)) (q := p (t v)) (t := fun w => X w=X v)
    (fun _ h₁ h₂ => hn (h₁.2.symm.trans h₂.2)) (fun _ h => h.1) (fun _ h => h.1)
  have h₁ := two (t u) ⟨u,hu',he,rfl⟩
  have h₂ := two (t v) ⟨v,hv',rfl,rfl⟩
  have h₃ := three hu h X (Or.inl rfl) (X v)
  omega

private theorem get_map (hu : U.length = 9) (h : Double (tests U V W))
    (t : R → F) (ht : t=Y ∨ t=Z) :
    ∃ f : F → F, (∀ i j, f i = f j → i=j) ∧ ∀ u ∈ U, t u = f (X u) := by
  have exists_at (x : F) : ∃ u ∈ U, X u = x := by
    apply (npos (p := fun u => X u = x)).mp
    rw [three hu h X (Or.inl rfl)]
    decide
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice exists_at
  have const (u : R) (hul : u ∈ U) : t u = t (a (X u)) :=
    repeated hu h t ht hul (ha _).1 (ha _).2.symm
  refine ⟨fun i => t (a i), ?_, const⟩
  intro i j hij
  apply Classical.byContradiction
  intro hne
  have hall (x : F) (hh : t (a x) = t (a j)) :
      n U (fun u => X u=x ∧ t u=t (a j)) = 3 := by
    rw [← three hu h X (Or.inl rfl) x]
    exact ncongr fun u hu' =>
      ⟨fun he => he.1, fun he => ⟨he, by rw [const u hu',he,hh]⟩⟩
  have hn := nboth (L := U)
    (p := fun u => X u=i ∧ t u=t (a j)) (q := fun u => X u=j ∧ t u=t (a j))
    (t := fun u => t u=t (a j)) (fun _ h₁ h₂ => hne (h₁.1.symm.trans h₂.1))
    (fun _ h => h.2) (fun _ h => h.2)
  rw [hall i hij, hall j rfl, three hu h t (Or.inr ht)] at hn
  omega

theorem get_thin (hu : U.length = 9) (h : Double (tests U V W)) :
    ∃ f g : F → F, (∀ i j, f i = f j → i=j) ∧ (∀ i j, g i = g j → i=j) ∧
    U.Perm (diagonals f g) := by
  obtain ⟨f,hf,fy⟩ := get_map hu h Y (Or.inl rfl)
  obtain ⟨g,hg,gz⟩ := get_map hu h Z (Or.inr rfl)
  refine ⟨f,g,hf,hg,?_⟩
  apply perm_of_nle (hu.trans (by rfl))
  intro u
  by_cases hn : 0 < n U (fun w => w=u)
  · have hm : u ∈ U := by simpa using (npos.mp hn : ∃ w ∈ U, w=u)
    have hd : u ∈ diagonals f g := by
      have all (i : F) : i ∈ alph := by revert i; decide
      apply List.mem_flatMap.mpr
      refine ⟨X u,all _,List.mem_map.mpr ⟨u.1,all _,?_⟩⟩
      change (u.1, X u, f (X u), g (X u), ()) = _
      rw [← fy u hm, ← gz u hm]
      rfl
    have ht : 0 < n (diagonals f g) (fun w => w=u) := npos.mpr ⟨u,hd,rfl⟩
    have hc := nboth (L := U) (p := fun w => w=u)
      (q := fun w => X w=X u ∧ w.1≠u.1) (t := fun w => X w=X u)
      (fun _ e z => z.2 (congrArg Prod.fst e)) (fun _ e => congrArg X e) (fun _ z => z.1)
    have lo := plane h X (Or.inl rfl) (X u) u.1
    have hi := three hu h X (Or.inl rfl) (X u)
    apply Nat.le_trans _ (show 1 ≤ n (diagonals f g) (fun w => w=u) from ht)
    omega
  · omega

end Ternary.Label.Recovery
