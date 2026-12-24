import Ternary.OrioleLatin

/-! Use two columns as coordinates and recover the other two. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

variable {l : Nat} {w : Z → Z → W}

structure Coordinates (I : Ax) (L : Fam) (i j : Nat) (w : Z → Z → W) : Prop where
  orth : Orthogonal I L
  row : i ∈ I
  col : j ∈ I
  cell : ∀ x y, w x y ∈ L
  first : ∀ x y, w x y i = x
  second : ∀ x y, w x y j = y

theorem component_pair (o : Orthogonal I L) (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) :
    ∃ w, Coordinates I L i j w := by
  let f (x y) := o.present hi hj ij x y
  exact ⟨fun x y => Classical.choose (f x y),o,hi,hj,
    fun x y => (Classical.choose_spec (f x y)).1,
    fun x y => (Classical.choose_spec (f x y)).2.1,
    fun x y => (Classical.choose_spec (f x y)).2.2⟩

def column (w : Z → Z → W) (i : Nat) (x y : Z) := w x y i

theorem Coordinates.square (p : Coordinates I L i j w)
    (hk : k ∈ I) (ik : i ≠ k) (jk : j ≠ k) : Latin (column w k) := by
  constructor
  · intro x a b e
    have q := p.orth.separate p.row hk ik (p.cell x a) (p.cell x b)
      ((p.first _ _).trans (p.first _ _).symm) e
    exact (p.second x a).symm.trans ((congrArg (fun v : W => v j) q).trans (p.second x b))
  · intro y a b e
    have q := p.orth.separate p.col hk jk (p.cell a y) (p.cell b y)
      ((p.second _ _).trans (p.second _ _).symm) e
    exact (p.first a y).symm.trans ((congrArg (fun v : W => v i) q).trans (p.first b y))

theorem Coordinates.two (p : Coordinates I L i j w)
    (hk : k ∈ I) (hl : l ∈ I) (kl : k ≠ l)
    (f : Latin (column w k)) (g : Latin (column w l)) (x y : Z) :
    plane (column w k) x y = y + plane (column w k) x 0 ∧
    plane (column w l) x y = y + -plane (column w k) x 0 := by
  rw [g.shift,negative f g _ x]
  · exact ⟨f.shift x y,rfl⟩
  · intro x y t a b
    have e := p.orth.separate hk hl kl (p.cell x y) (p.cell 0 t) a b
    exact (p.first x y).symm.trans ((congrArg (fun v : W => v i) e).trans (p.first 0 t))

theorem perm_cover {α : Type} {A B : List α} (d : A.Nodup)
    (h : A ⊆ B) (n : B.length = A.length) : B.Perm A := by
  classical
  induction A generalizing B with
  | nil => rw [List.length_eq_zero_iff.mp n]
  | cons a A ih =>
    have u := List.nodup_cons.mp d
    have b : a ∈ B := h List.mem_cons_self
    have s : A ⊆ B.erase a := by
      intro i hi
      have ne : i ≠ a := by intro e;subst i;exact u.1 hi
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ hi))
    exact (List.perm_cons_erase b).trans (.cons _ (ih u.2 s (by rw [List.length_erase_of_mem b,n];rfl)))

end Ternary.Oriole
