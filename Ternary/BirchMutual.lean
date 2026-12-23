import Ternary.BirchFaces

/-! Fix one mutual pair, in any dimension, and record the other two choices in dimension five. -/
namespace Ternary.Birch
open Lower Chart Joint Zinc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j : Fin d} {f : Fin d → Fin d}

theorem Charged.double_edge (u : Charged L s f) (hi : i ≠ s) (hj : j ≠ s)
    (p : f i = j) (q : f j = i) : 4 ≤ Xij L i j := by
  have e := u.budget i j
  simpa [bill,spill,pick,hi,hj,p,q] using e

theorem Charged.mutual (u : Charged L s f) (cost : C L 2 < 3*(d-1)) :
    ∃ i j, s ≠ i ∧ s ≠ j ∧ i ≠ j ∧ f i = j ∧ f j = i ∧ 4 ≤ Xij L i j := by
  apply Classical.byContradiction
  intro none
  have row (i) : sumI (pick s f i) ≤ sumI (spill s f i) := by
    apply sumI_mono
    intro j
    by_cases a : i=s
    · simp [spill,pick,a]
    by_cases b : j=s
    · simp [spill,pick,b]
    by_cases c : j=f i
    · have g : i ≠ f j := fun e =>
        none ⟨i,j,Ne.symm a,Ne.symm b,by rw [c]; exact (u.chosen i a).1,
          c.symm,e.symm,u.double_edge a b c.symm e.symm⟩
      simp [spill,pick,g]
    simp [spill,pick,c]
  have lo := sumI_mono row
  rw [amount] at lo
  have := u.strays
  omega

abbrev Edges := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def wt : Edges → Nat
  | (a,b,c,d,e,f,g,h,i,j) => a+b+c+d+e+f+g+h+i+j

def edge (L : List (Box 5)) (s i j k l : Fin 5) : Edges :=
  (Xij L i j,Xij L i k,Xij L i l,Xij L i s,Xij L j k,Xij L j l,
    Xij L j s,Xij L k l,Xij L k s,Xij L l s)

/-- Either the other two vertices can pair up or each has its own
edge of weight at least three. -/
def admissible (a b _c _d e f g h i _j : Nat) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ e ≠ 1 ∧ f ≠ 1 ∧ h ≠ 1 ∧
  ((4 ≤ e) ∨ ((3 ≤ a ∨ 3 ≤ f ∨ 3 ≤ g) ∧ (3 ≤ b ∨ 3 ≤ h ∨ 3 ≤ i ∨ 3 ≤ e)) ∨
    (3 ≤ e ∧ (3 ≤ b ∨ 3 ≤ h ∨ 3 ≤ i)))

instance (a b c d e f g h i j : Nat) : Decidable (admissible a b c d e f g h i j) := by
  unfold admissible
  infer_instance

section
variable {A : List (Box 5)} {p q r t w : Fin 5} {g : Fin 5 → Fin 5}

theorem edge_sum (A : List (Box 5)) (fr : Five p q r t w) :
    wt (edge A p q r t w) = C A 2 := by
  have e := sum_Xij A
  have z (i) : Xij A i i = 0 := by simp [Xij]
  simp only [five_sum fr,z,
    Xij_symm A p q,Xij_symm A p r,Xij_symm A p t,Xij_symm A p w,
    Xij_symm A r q,Xij_symm A t q,Xij_symm A t r,
    Xij_symm A w q,Xij_symm A w r,Xij_symm A w t] at e
  simp only [edge,wt]
  omega

theorem five_intro (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t) (pw : p ≠ w)
    (qr : q ≠ r) (qt : q ≠ t) (qw : q ≠ w)
    (rt : r ≠ t) (rw : r ≠ w) (tw : t ≠ w) : Five p q r t w := by
  have all : ∀ a b c d e : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      ∀ i, i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e := by decide +kernel
  exact ⟨pq,pr,pt,pw,qr,qt,qw,rt,rw,tw,all _ _ _ _ _ pq pr pt pw qr qt qw rt rw tw⟩

theorem legal (u : Charged A p g) (cov : Double A) (a : C A 0 = 0) (fr : Five p q r t w) :
    admissible (Xij A q r) (Xij A q t) (Xij A q w) (Xij A q p)
      (Xij A r t) (Xij A r w) (Xij A r p) (Xij A t w) (Xij A t p) (Xij A w p) := by
  obtain ⟨pq,pr,pt,pw,qr,qt,qw,rt,rw,tw,all⟩ := fr
  have ne {x y} (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :=
    Wren.no_lone_pair cov (by omega) xy (u.off x px.symm) (u.off y py.symm)
  refine ⟨ne qr pq pr,ne qt pq pt,ne rt pr pt,ne rw pr pw,ne tw pt pw,?_⟩
  have left : g r = t ∨ 3 ≤ Xij A q r ∨ 3 ≤ Xij A r w ∨ 3 ≤ Xij A r p := by
    obtain ⟨diff,e⟩ := u.chosen r pr.symm
    rcases all (g r) with eq|eq|eq|eq|eq
    · rw [eq] at e; exact .inr (.inr (.inr e))
    · rw [eq,Xij_symm] at e; exact .inr (.inl e)
    · exact (diff eq.symm).elim
    · exact .inl eq
    · rw [eq] at e; exact .inr (.inr (.inl e))
  have right : g t = r ∨ 3 ≤ Xij A q t ∨ 3 ≤ Xij A t w ∨ 3 ≤ Xij A t p := by
    obtain ⟨diff,e⟩ := u.chosen t pt.symm
    rcases all (g t) with eq|eq|eq|eq|eq
    · rw [eq] at e; exact .inr (.inr (.inr e))
    · rw [eq,Xij_symm] at e; exact .inr (.inl e)
    · exact .inl eq
    · exact (diff eq.symm).elim
    · rw [eq] at e; exact .inr (.inr (.inl e))
  rcases left with y|y
  · rcases right with z|z
    · exact .inl (u.double_edge pr.symm pt.symm y z)
    have e := (u.chosen r pr.symm).2
    rw [y] at e
    exact .inr (.inr ⟨e,z⟩)
  refine .inr (.inl ⟨y,?_⟩)
  rcases right with z|z|z|z
  · have e := (u.chosen t pt.symm).2
    rw [z,Xij_symm] at e
    exact .inr (.inr (.inr e))
  · exact .inl z
  · exact .inr (.inl z)
  · exact .inr (.inr (.inl z))

end
end Ternary.Birch
