import Ternary.BrantBound

namespace Ternary.Cormorant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {n b r q : Nat} {G H : List (List α)} {x y : List α} {s : α}

/-! Rows and ordered transversals of finite grids. -/

section
/-- Ordered choices of one element of each row; repetitions count. -/
def product (x : List α) (y : List β) : List (α × β) :=
  x.flatMap fun a => y.map fun b => (a,b)

theorem product_mem (u : α) (v : β) (x : List α) (y : List β) :
    (u,v) ∈ product x y ↔ u ∈ x ∧ v ∈ y := by
  simp [product]

theorem product_size (x : List α) (y : List β) :
    (product x y).length=x.length*y.length := by
  induction x with
  | nil => simp [product]
  | cons a x ih =>
    change ((y.map fun b => (a,b)) ++ product x y).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def paths : List (List α) → List (List α)
  | [] => [[]]
  | x::G => (product x (paths G)).map fun p => p.1 :: p.2

theorem paths_cons {u : List α} :
    u ∈ paths (x::G) ↔ ∃ a ∈ x, ∃ t ∈ paths G, u=a::t := by
  rw [paths,List.mem_map]
  constructor
  · rintro ⟨⟨a,t⟩,h,rfl⟩
    exact ⟨a,(product_mem _ _ _ _ |>.mp h).1,t,(product_mem _ _ _ _ |>.mp h).2,rfl⟩
  · rintro ⟨a,ha,t,ht,rfl⟩
    exact ⟨(a,t),(product_mem _ _ _ _).mpr ⟨ha,ht⟩,rfl⟩

theorem prepend {u : List α} (ha : s ∈ x) (hu : u ∈ paths G) :
    s::u ∈ paths (x::G) := paths_cons.mpr ⟨s,ha,u,hu,rfl⟩

theorem paths_axes (ht : x ∈ paths G) : x ⊆ G.flatten := by
  induction G generalizing x with
  | nil => simp [paths] at ht; simp [ht]
  | cons y G ih =>
    obtain ⟨a,ha,t,ht',rfl⟩ := paths_cons.mp ht
    intro i hi
    rw [List.flatten_cons,List.mem_append]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact .inl ha
    · exact .inr (ih ht' hi)

def Rows (n : Nat) (G : List (List α)) := ∀ x ∈ G, x.length=n

theorem Rows.cons (h : Rows n (x::G)) : x.length=n ∧ Rows n G :=
  ⟨h x (by simp), fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem Rows.vol (h : Rows n G) : (paths G).length=n^G.length := by
  induction G with
  | nil => simp [paths]
  | cons x G ih =>
    rw [paths,List.length_map,product_size,h.cons.1,ih h.cons.2,
        List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem Rows.size (h : Rows n G) : G.flatten.length=n*G.length := by
  induction G with
  | nil => simp
  | cons x G ih =>
    rw [List.flatten_cons,List.length_append,h.cons.1,ih h.cons.2,
        List.length_cons,Nat.mul_succ,Nat.add_comm]

structure Thin (H G : List (List α)) : Prop where
  size : H.length=G.length
  axes : H.flatten.Sublist G.flatten
  choices : paths H ⊆ paths G

theorem Thin.trans {K : List (List α)} (a : Thin H G) (b : Thin G K) : Thin H K :=
  ⟨a.size.trans b.size,a.axes.trans b.axes,fun _ h => b.choices (a.choices h)⟩

theorem Thin.cons (u : x.Sublist y) (v : Thin H G) : Thin (x::H) (y::G) := by
  refine ⟨by simp [v.size],?_,?_⟩
  · rw [List.flatten_cons,List.flatten_cons]
    exact u.append v.axes
  · intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := paths_cons.mp ht
    exact prepend (u.subset ha) (v.choices hb)

theorem thin_rows (h : Rows q G) (hn : n≤q) : ∃ H, Thin H G ∧ Rows n H := by
  induction G with
  | nil => exact ⟨[],⟨rfl,.refl _,fun _ m => m⟩,by simp [Rows]⟩
  | cons x G ih =>
    obtain ⟨K,k,w⟩ := ih h.cons.2
    refine ⟨x.take n :: K,Thin.cons (List.take_sublist n x) k,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [h.cons.1,Nat.min_eq_left hn]
    · exact w z hz
end

/-! Finite row thinning for a table of arbitrary width. -/

section
theorem filter_size (x : List α) (p : α → Bool) :
    (x.filter p).length + (x.filter fun a => !(p a)).length=x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

/-- A nonempty palette and a length budget give identical rows. -/
theorem pigeon [DecidableEq β] (palette : List β) (f : α → β)
    (values : ∀ a ∈ x, f a ∈ palette) (h : n*palette.length<x.length) :
    ∃ z : List α, z.Sublist x ∧ z.length=n ∧ ∀ a ∈ z, ∀ b ∈ z, f a=f b := by
  induction palette generalizing x with
  | nil =>
    cases x with
    | nil => simp at h
    | cons u x => have := values u (by simp); simp at this
  | cons c p ih =>
    let test (a : α) := decide (f a=c)
    by_cases g : n ≤ (x.filter test).length
    · let z := (x.filter test).take n
      have val (a : α) (ha : a ∈ z) : f a=c := by
        have := (List.mem_filter.mp ((List.take_sublist n _).subset ha)).2
        exact of_decide_eq_true this
      exact ⟨z,(List.take_sublist _ _).trans List.filter_sublist,
        by simp [z,Nat.min_eq_left g],fun a ha b hb => (val a ha).trans (val b hb).symm⟩
    · rw [List.length_cons,Nat.mul_succ] at h
      have w := filter_size x test
      have tail : ∀ a ∈ x.filter (fun u => !(test u)), f a∈p := by
        intro a ha
        have e := List.mem_filter.mp ha
        have ne : f a≠c := by simpa [test] using e.2
        exact (List.mem_cons.mp (values a e.1)).resolve_left ne
      obtain ⟨z,zs,zl,zc⟩ := ih tail (by omega)
      exact ⟨z,zs.trans List.filter_sublist,zl,zc⟩

theorem table [DecidableEq γ] (palette : List γ) (f : α → β → γ) (l : List β)
    (val : ∀ a t, f a t ∈ palette) (hn : 0<n)
    (h : n*(palette.length+1)^l.length ≤ x.length) :
    ∃ z : List α, z.Sublist x ∧ z.length=n ∧
      ∀ a ∈ z, ∀ b ∈ z, ∀ t ∈ l, f a t=f b t := by
  induction l generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
    exact ⟨x.take n, List.take_sublist n x,by simp [Nat.min_eq_left h],by simp⟩
  | cons t l ih =>
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_succ] at h
    have pos : 0 < n*(palette.length+1)^l.length :=
      Nat.mul_pos hn (Nat.pow_pos (Nat.succ_pos _))
    obtain ⟨w,ws,wl,wv⟩ := pigeon (n:=n*(palette.length+1)^l.length)
      (x:=x) palette (fun a => f a t) (fun a _ => val a t) (by omega)
    obtain ⟨z,zs,zl,zv⟩ := ih (x:=w) (by omega)
    refine ⟨z,zs.trans ws,zl,?_⟩
    intro a ha b hb u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact wv _ (zs.subset ha) _ (zs.subset hb)
    · exact zv a ha b hb u hu
end

/-! Homogeneous subarrays for arbitrary finite palettes. -/

section
/-- Width sufficient to retain n entries per row in one colour. -/
def thinning (p n : Nat) : Nat → Nat
  | 0 => n
  | k+1 =>
    let b := thinning p n k
    max b (n*(p+1)^(b^k))

theorem unicolor [DecidableEq β] (palette : List β) (f : List α → β)
    (val : ∀ t, f t ∈ palette) (hn : 0<n) (row : Rows q G)
    (len : G.length=r) (h : thinning palette.length n r≤q) :
    ∃ H, Thin H G ∧ Rows n H ∧
      ∀ a ∈ paths H, ∀ b ∈ paths H, f a=f b := by
  induction r generalizing q G f with
  | zero =>
    have hg := List.eq_nil_of_length_eq_zero len
    subst G
    refine ⟨[],⟨rfl,.refl _,fun _ m => m⟩,by simp [Rows],?_⟩
    simp [paths]
  | succ r ih =>
    match G with
    | [] => simp at len
    | x::G =>
      have he : G.length=r := Nat.succ.inj len
      subst r
      let B := thinning palette.length n G.length
      have z : max B (n*(palette.length+1)^(B^G.length)) ≤ q := h
      obtain ⟨K,thin,w⟩ := thin_rows row.cons.2 (Nat.le_trans (Nat.le_max_left _ _) z)
      have hw : n*(palette.length+1)^(paths K).length≤x.length := by
        rw [w.vol,thin.size,row.cons.1]
        exact Nat.le_trans (Nat.le_max_right _ _) z
      obtain ⟨u,us,ul,uv⟩ := table palette (fun a t => f (a::t)) (paths K)
        (fun _ _ => val _) hn hw
      obtain ⟨a,ha⟩ : ∃ a, a ∈ u := by
        cases u with
        | nil => simp at ul; omega
        | cons a l => exact ⟨a,by simp⟩
      have tr : thinning palette.length n G.length≤B := Nat.le_refl _
      have recTail : ∃ J, Thin J K ∧ Rows n J ∧
        ∀ t ∈ paths J, ∀ s ∈ paths J, f (a::t)=f (a::s) := by
        exact ih (fun t => f (a::t)) (fun _ => val _) w thin.size tr
      obtain ⟨J,sub,rj,cj⟩ := recTail
      refine ⟨u::J,Thin.cons us (sub.trans thin),?_,?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · exact ul
        · exact rj _ hl
      intro t ht s hs
      obtain ⟨i,hi,tt,ht',rfl⟩ := paths_cons.mp ht
      obtain ⟨j,hj,ss,hs',rfl⟩ := paths_cons.mp hs
      exact (uv _ hi _ ha _ (sub.choices ht')).trans
        ((cj _ ht' _ hs').trans (uv _ ha _ hj _ (sub.choices hs')))
end

end Ternary.Cormorant
