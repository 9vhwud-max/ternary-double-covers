import Ternary.ColourBasic

/-! Every choice of the six singleton letters gives a genuine optimum. -/
namespace Ternary.Label
open S3

theorem as_perm (f : Fin 3 → Fin 3) (hf : ∀ i j, f i = f j → i = j) :
    ∃ s, f = act s := by
  have test : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ s ∈ perms, a = act s 0 ∧ b = act s 1 ∧ c = act s 2 := by decide +kernel
  obtain ⟨s,_,e₀,e₁,e₂⟩ := test (f 0) (f 1) (f 2)
    (fun e => by have := hf _ _ e; contradiction)
    (fun e => by have := hf _ _ e; contradiction)
    (fun e => by have := hf _ _ e; contradiction)
  refine ⟨s, ?_⟩
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> assumption

private def rest (u : Point 3) : Box 3 := (.omitOne u.1, .omitOne u.2.1, .omitOne u.2.2.1, ())

private theorem add_tally {d : Nat} (A B : List (Box d)) (x : Point d) :
    tally (A++B) x = tally A x + tally B x := by simp [tally]

private theorem paired (L : List (Fin 3 × Point 3)) (v : Fin 3) (x : Point 3) :
    tally (L.map thick) (v,x) + tally (L.map full) (v,x) =
    tally (L.map fun p => rest p.2) x := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,a,b,c,u⟩
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    change (Side.hit (.one i) v * hit (rest (a,b,c,u)) x + _) +
      (Side.hit (.omitOne i) v * hit (rest (a,b,c,u)) x + _) = _
    by_cases h : v=i <;> simp only [Side.hit, h, ite_true, ite_false, Nat.zero_mul,
      Nat.one_mul, Nat.zero_add] at ih ⊢ <;> omega

private def value (f g : Fin 3 → Fin 3) (v x y z : Fin 3) :=
  (hit (thin (0,diagonal f g 0)) (v,x,f y,g z,()) +
    (hit (thin (1,diagonal f g 0)) (v,x,f y,g z,()) +
    (hit (thin (2,diagonal f g 0)) (v,x,f y,g z,()) +
    (hit (thin (0,diagonal f g 1)) (v,x,f y,g z,()) +
    (hit (thin (1,diagonal f g 1)) (v,x,f y,g z,()) +
    (hit (thin (2,diagonal f g 1)) (v,x,f y,g z,()) +
    (hit (thin (0,diagonal f g 2)) (v,x,f y,g z,()) +
    (hit (thin (1,diagonal f g 2)) (v,x,f y,g z,()) +
    (hit (thin (2,diagonal f g 2)) (v,x,f y,g z,()) +
    (0)))))))))) +
    (hit (rest (permuted f g abc)) (x,f y,g z,()) +
    (hit (rest (permuted f g acb)) (x,f y,g z,()) +
    (hit (rest (permuted f g bac)) (x,f y,g z,()) +
    (hit (rest (permuted f g bca)) (x,f y,g z,()) +
    (hit (rest (permuted f g cab)) (x,f y,g z,()) +
    (hit (rest (permuted f g cba)) (x,f y,g z,()) +
    (0)))))))

private theorem check_all : ∀ v x y z : Fin 3, value id id v x y z = 2 := by decide +kernel

theorem family_double (f g : Fin 3 → Fin 3) (hf : ∀ i j, f i = f j → i = j)
    (hg : ∀ i j, g i = g j → i = j) (c : Colour) : Double (family f g c) := by
  have eq (v x y z : Fin 3) : value f g v x y z = 2 := by
    have hf' (i j) : (f i = f j) = (i = j) := propext ⟨hf i j,congrArg f⟩
    have hg' (i j) : (g i = g j) = (i = j) := propext ⟨hg i j,congrArg g⟩
    have he := check_all v x y z
    simp only [value,diagonal,thin,hit,rest,permuted,Side.hit,hf',hg',id_eq] at he ⊢
    exact he
  intro p
  rcases p with ⟨v,x,y,z,⟨⟩⟩
  erw [family,add_tally (d:=4),add_tally (d:=4),paired,labels,List.map_map]
  obtain ⟨s,rfl⟩ := as_perm f hf
  obtain ⟨t,rfl⟩ := as_perm g hg
  have he := eq v x (act (inv s) y) (act (inv t) z)
  unfold value at he
  rw [act_inv,act_inv] at he
  exact he

theorem family_length (f g : Fin 3 → Fin 3) (c : Colour) : (family f g c).length = 21 := by
  simp [family,diagonals,labels,alph,perms]

def standard (c : Colour) := family id id c

theorem standard_double (c : Colour) : Double (standard c) :=
  family_double _ _ (fun _ _ e => e) (fun _ _ e => e) _

end Ternary.Label
