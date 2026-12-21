import Ternary.VaultEcho

/-! A monochromaticity test only on boxes seen at the given starred tail. -/
namespace Ternary.Vault
open Active Chart Lower SupportCode
variable {n : Nat} {A : List (Box (n+1))}

private theorem local_mark (b : Box (n+1)) (w : Window n) (t r : Fin 3)
    (ne : r ≠ t) (mono : oddHit (d:=n+1) (none,w) b = 1 → b.1 = .one t) :
    oddHit (d:=n+1) (none,w) b ≤ oddHit (d:=n+1) (some t,w) b ∧
    (oddHit (d:=n+1) (none,w) b = oddHit (d:=n+1) (some t,w) b →
      oddHit (d:=n+1) (some r,w) b % 2 = markAt (n:=n+1) (none,w) b 0 % 2) := by
  have s : ∀ v, overlap none (.one v) = 1 := by decide
  have p : ∀ v, overlap none (.omitOne v) = 2 := by decide
  cases e : b.1 with
  | one q =>
    simp only [oddHit,vol,e,s,markAt,isPair,Nat.one_mul] at mono ⊢
    by_cases a : t = q
    · subst q;simp [overlap,Side.hit,ne]
    have z : vol w b.2 % 2 = 0 := by
      have no : vol w b.2 % 2 ≠ 1 := fun y => a (Side.one.inj (mono y)).symm
      omega
    by_cases f : r=q <;> simp [overlap,Side.hit,f,z,a]
  | omitOne q =>
    simp only [oddHit,vol,e,p,markAt,isPair,Nat.one_mul]
    by_cases a : t = q
    · subst q;simp [overlap,Side.hit,ne]
    by_cases f : r=q <;> simp [overlap,Side.hit,f,a] <;> omega

private theorem local_compare (w : Window n) (t r : Fin 3) (ne : r ≠ t)
    (mono : ∀ b ∈ A, oddHit (d:=n+1) (none,w) b = 1 → b.1 = .one t) :
    count A (none,w) ≤ count A (some t,w) ∧
    (count A (none,w) = count A (some t,w) →
      count A (some r,w) % 2 = field A 0 (none,w) % 2) := by
  induction A with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons b A ih =>
    obtain ⟨a,e⟩ := ih (fun c h => mono c (List.mem_cons_of_mem b h))
    obtain ⟨u,v⟩ := local_mark b w t r ne (mono b (by simp))
    simp only [count,field,total_cons] at a e ⊢
    constructor
    · omega
    intro k
    have := e (by omega)
    have := v (by omega)
    omega

theorem local_echo (h : Double A) (w : Window n) (t : Fin 3)
    (mono : ∀ b ∈ A, oddHit (d:=n+1) (none,w) b = 1 → b.1 = .one t)
    (two : count A (none,w) = 2) (odd : field A 0 (none,w) % 2 = 1) :
    4 ≤ count A (some t,w) := by
  obtain ⟨r,ne⟩ : ∃ r : Fin 3, r ≠ t := by
    by_cases q : t=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm q⟩
  obtain ⟨a,b⟩ := local_compare w t r ne mono
  have c : count A (some t,w) % 2 = 0 := (on_line h 0 (none,w) (some t)).2
  have d : count A (some r,w) % 2 = 0 := (on_line h 0 (none,w) (some r)).2
  omega

open Active.Refine.Foot.Offset.Carrier

theorem same_echo (h : Double A) (w : Window n) (t : Fin 3)
    (two : count A (none,w) = 2) (odd : field A 0 (none,w) % 2 = 1)
    {a b : Box n} (ne : a ≠ b)
    (ma : (show Box (n+1) from (.one t,a)) ∈ A)
    (mb : (show Box (n+1) from (.one t,b)) ∈ A)
    (ha : oddHit w a = 1) (hb : oddHit w b = 1) :
    4 ≤ count A (some t,w) := by
  refine local_echo h w t ?_ two odd
  intro c mc hc
  let pref (u : Box n) : Box (n+1) := (.one t,u)
  have atp (u) (m : pref u ∈ A) (hit : oddHit w u = 1) :
      pref u ∈ atPoint A (none,w) := by
    have s : ∀ v, overlap none (.one v) = 1 := by decide
    refine marked.mpr ⟨m,?_⟩
    simpa only [pref,oddHit,vol,s,Nat.one_mul] using hit
  have aa := atp a ma ha
  have bb := atp b mb hb
  have cc : c ∈ atPoint A (none,w) := marked.mpr ⟨mc,hc⟩
  have diff : pref a ≠ pref b := fun e => ne (congrArg Prod.snd e)
  obtain ⟨y,z,q⟩ := Active.Refine.Foot.Offset.Carrier.two two
  simp only [q,List.mem_cons,List.not_mem_nil,or_false] at aa bb cc
  have alt : c = pref a ∨ c = pref b := by grind
  rcases alt with rfl|rfl <;> rfl

end Ternary.Vault
