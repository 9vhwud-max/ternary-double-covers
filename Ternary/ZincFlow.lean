import Ternary.ZincLow
import Ternary.PullOff

/-! Three linear identities for a pair of transverse cuts. The exchange
identity is an identity of individual supports, not an inequality on
averages or on a relaxation. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

variable {d : Nat}

def Keeps (i j : Fin (d+1)) (p : Fin d) : Prop :=
  ∀ x : Box (d+1), axis (shrink x i) p = axis x j

private theorem mark (j : Fin d) : ∃ b : Box d, ∀ i, isPair (axis b i) = if i=j then 1 else 0 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases j using Fin.cases with
    | zero =>
      have emp (n : Nat) : ∃ x : Box n, ∀ i, isPair (axis x i) = 0 := by
        induction n with
        | zero => exact ⟨(),fun i => Fin.elim0 i⟩
        | succ n step =>
          obtain ⟨x,hx⟩ := step
          exact ⟨(.one 0,x), Fin.cases rfl (fun i => hx i)⟩
      obtain ⟨x,hx⟩ := emp d
      refine ⟨(.omitOne 0,x),Fin.cases (by simp [axis,isPair]) ?_⟩
      intro i
      rw [ite_eq_right (Fin.succ_ne_zero i)]
      exact hx _
    | succ j =>
      obtain ⟨x,hx⟩ := ih j
      refine ⟨(.one 0,x),Fin.cases (by simp [axis,isPair,Ne.symm (Fin.succ_ne_zero j)]) ?_⟩
      intro i
      simp only [Fin.succ_inj]
      exact hx i

theorem separate {i j k : Fin (d+1)} {p q : Fin d}
    (hj : Keeps i j p) (hk : Keeps i k q) (ne : j ≠ k) : p ≠ q := by
  intro e
  subst q
  obtain ⟨b,hb⟩ := mark j
  have a := hb j
  rw [← hj, hk, hb, ite_eq_right (Ne.symm ne), ite_eq_left rfl] at a
  contradiction

theorem one_eq (L : List (Box (d+1))) (v : Fin 3)
    {i j : Fin (d+1)} {p : Fin d} (ne : i ≠ j) (hj : Keeps i j p) :
    Y L i j v = Xi (restrictList L i v) p := by
  unfold Y Xi
  rw [restrict_total]
  apply congrArg (total L)
  funext x
  simp only [ne,ite_false,hj x,pairs_shrink x i]
  grind

def deg (L : List (Box d)) (i : Fin d) := sumI (Xij L i)

def bar (L : List (Box d)) (i j : Fin d) :=
  total L (fun b => (1+isPair (axis b i)) *
    (if pairs b = 2+isPair (axis b i) then isPair (axis b j) else 0))

def cell (L : List (Box d)) (i j k : Fin d) :=
  total L (fun b => (1+isPair (axis b i)) *
    (if pairs b = 2+isPair (axis b i) then isPair (axis b j)*isPair (axis b k) else 0))

theorem bar_eq (L : List (Box (d+1))) {i j : Fin (d+1)}
    {p : Fin d} (hj : Keeps i j p) :
    sum3 (fun v => deg (restrictList L i v) p) = bar L i j := by
  simp only [deg,deg2,sum3,restrict_total,← total_plus,← Nat.add_mul,side_mass,bar]
  apply congrArg (total L)
  funext b
  rw [hj b,pairs_shrink b i]
  simp only [Nat.add_right_cancel_iff]

theorem cell_eq (L : List (Box (d+1))) {i j k : Fin (d+1)} {p q : Fin d}
    (hj : Keeps i j p) (hk : Keeps i k q) (ne : j ≠ k) :
    sum3 (fun v => Xij (restrictList L i v) p q) = cell L i j k := by
  have pq := separate hj hk ne
  simp only [Xij,pq,ite_false,sum3,restrict_total,← total_plus,← Nat.add_mul,side_mass,cell]
  apply congrArg (total L)
  funext b
  rw [hj b,hk b,pairs_shrink b i]
  simp only [Nat.add_right_cancel_iff]

theorem bar_balance (L : List (Box d)) {i j : Fin d} (ne : i ≠ j) :
    ∃ t, bar L i j+Xij L i j = deg L j+2*t := by
  refine ⟨total L (fun b => if pairs b=3 then
    isPair (axis b i)*isPair (axis b j) else 0),?_⟩
  simp only [deg,deg2,Xij,ne,ite_false,bar,← total_scale,← total_plus]
  apply congrArg (total L)
  funext b
  cases axis b i <;> cases axis b j <;> simp [isPair] <;> grind

theorem cell_balance (L : List (Box (d+1))) {i j k : Fin (d+1)}
    (ij : i ≠ j) (ik : i ≠ k) (ne : j ≠ k) :
    ∃ t, cell L i j k = Xij L j k+2*t := by
  refine ⟨total L (fun b => if pairs b=3 then
    isPair (axis b i)*isPair (axis b j)*isPair (axis b k) else 0),?_⟩
  simp only [Xij,ne,ite_false,cell,← total_scale,← total_plus]
  apply congrArg (total L)
  funext b
  obtain ⟨p,hp⟩ := keep i j ij
  obtain ⟨q,hq⟩ := keep i k ik
  have np := separate (i:=i) (p:=p) (q:=q) hp hq ne
  have lo : isPair (axis b j)+isPair (axis b k) ≤ pairs (shrink b i) := by
    rw [← hp, ← hq, ← sumI_pairs]
    have a := sumI_mono (fun x => show isPair (axis (shrink b i) p)*(if x=p then 1 else 0)+
        isPair (axis (shrink b i) q)*(if x=q then 1 else 0) ≤ isPair (axis (shrink b i) x) by
      by_cases z : x=p
      · simp [z,np]
      by_cases y : x=q
      · simp [y,Ne.symm np]
      simp [z,y])
    simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using a
  have e := pairs_shrink b i
  cases h : axis b i <;> cases g : axis b j <;> cases f : axis b k <;>
    simp [h,g,f,isPair] at lo e ⊢ <;> grind

theorem width1 (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => C (restrictList L i v) 1) + Xi L i = C L 1+2*deg L i := by
  rw [per_axis,deg,deg2]
  simp only [C,Xi,← total_scale,← total_plus]
  apply congrArg (total L)
  funext b
  rw [pairs_shrink b i]
  cases axis b i <;> simp [isPair] <;> grind

end Ternary.Zinc
