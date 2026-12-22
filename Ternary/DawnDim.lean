import Ternary.DawnDimGrowth

/-! Effective dimension of a rooted indecomposable family. -/
namespace Ternary.DawnDim
open Lower Chart CometCore
open scoped Classical
set_option maxHeartbeats 1200000

variable {α : Type} {d : Nat} {L : List α} {C V : List (Box d)}

/-- Count coordinates on which the listed tensors do not all use the same side. -/
noncomputable def width (L : List α) (b : α → Box d) :=
  sumI (fun i => if Varies L (fun a => axis (b a) i) then 1 else 0)

theorem rankGrowth (b : α → Box d) (pos : 0 < L.length)
    (h : Linked L (fun a => hit (b a))) :
    ∃ I J : List α, L.Perm (I++J) ∧ I.Nodup ∧
      Indep I (fun a => hit (b a)) ∧ I.length = width L b + 1 := by
  induction d with
  | zero =>
    cases L with
    | nil => contradiction
    | cons a L =>
      refine ⟨[a],L,List.Perm.refl _,by simp,?_,rfl⟩
      intro u p c m
      simp only [List.mem_singleton] at m;subst c
      simpa [comb,hit] using p ()
  | succ d ih =>
    let s (a : α) := (b a).1
    let f (a : α) := (b a).2
    have link : Linked L (join s (fun a => hit (f a))) := h
    obtain ⟨I,J,p,nd,k,e⟩ := ih f (projectLinked s link)
    have z : width L b = (if Varies L s then 1 else 0) + width L f := by
      unfold width
      rw [sumI]
      rfl
    by_cases v : Varies L s
    · obtain ⟨a,K,p',nd',k'⟩ := gain s link v k nd p
      refine ⟨a::I,K,p',nd',k',?_⟩
      simp only [List.length_cons,z,ite_eq_left v];omega
    refine ⟨I,J,p,nd,joinIndep s k,?_⟩
    rw [z,ite_eq_right v,Nat.zero_add,e]

private theorem permTotal {L M : List α} (p : L.Perm M) (f : α → Nat) :
    total L f = total M f := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ i j => exact i.trans j

theorem circuitBound (b : α → Box d) (pos : 0 < L.length)
    (h : Linked L (fun a => hit (b a)))
    (ev : ∀ t, total L (fun a => hit (b a) t) % 2 = 0) :
    width L b + 2 ≤ L.length := by
  obtain ⟨I,J,p,_,k,e⟩ := rankGrowth b pos h
  have y := p.length_eq
  rw [List.length_append] at y
  cases J with
  | cons c J => rw [List.length_cons] at y;omega
  | nil =>
    rw [List.append_nil] at p
    have u := k (fun _ => 1) (fun t => by
      have f := ev t
      rw [permTotal p] at f
      simpa only [comb,Nat.one_mul] using f)
    cases I with
    | nil => simp at e
    | cons a I => have bad := u a (by simp);contradiction

private theorem fullHit (b : Box d) : ∃ t, hit b t = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨i,y⟩ := sideSome b.1
    obtain ⟨x,e⟩ := ih b.2
    exact ⟨(i,x),by simp [hit,e,y]⟩

private theorem nonempty {L : List α} {a : α} (m : a ∈ L) : 0 < L.length := by
  cases L with
  | nil => contradiction
  | cons _ _ => simp

private theorem selected {v : Box d} (r : Rooted C [v]) (p : PrimeList C)
    (y : Box d → Bool) (out : y v = false)
    (nz : ∃ a ∈ (C++[v]), y a = true) :
    ∃ x, comb (C++[v]) hit (fun b => if y b then 1 else 0) x % 2 ≠ 0 := by
  apply Classical.byContradiction;intro no
  have z (x) : tally (C.filter y) x % 2 = 0 := by
    have a : comb (C++[v]) hit (fun b => if y b then 1 else 0) x % 2 = 0 :=
      Classical.byContradiction (fun n => no ⟨x,n⟩)
    have f (A : List (Box d)) :
        tally (A.filter y) x = comb A hit (fun b => if y b then 1 else 0) x := by
      induction A with
      | nil => rfl
      | cons b A ih =>
        cases e : y b <;> simp [e,tally,comb] at ih ⊢ <;> rw [ih]
    have q := f (C++[v])
    rw [←q] at a
    simpa [out] using a
  have mp := (List.filter_append_perm y C).symm
  have l : 0 < (C.filter y).length := by
    obtain ⟨a,m,g⟩ := nz
    rcases List.mem_append.mp m with m|m
    · exact nonempty (List.mem_filter.mpr ⟨m,g⟩)
    simp only [List.mem_singleton] at m
    rw [m,out] at g;contradiction
  by_cases q : 0 < (C.filter fun a => !y a).length
  · exact p _ _ [] (by simp) ⟨mp,l,q,z⟩
  have a : (C.filter fun a => !y a) = [] := List.length_eq_zero_iff.mp (by omega)
  rw [a,List.append_nil] at mp
  obtain ⟨x,hx⟩ := fullHit v
  have e := r.odd x
  have j : tally C x = tally (C.filter y) x := permTotal mp (fun b => hit b x)
  rw [j,z] at e
  simp [tally,hx] at e

theorem rootedLinked {v : Box d} (r : Rooted C [v]) (p : PrimeList C) :
    Linked (C++[v]) hit := by
  have ev (x) : comb (C++[v]) hit (fun _ => 1) x % 2 = 0 := by
    have y := close r x
    simp only [comb,Nat.one_mul]
    change tally _ _ % 2 = 0
    omega
  intro y a b
  refine ⟨fun _ => 1,ev,?_⟩
  cases g : y v with
  | false => exact selected r p y g a
  | true =>
    obtain ⟨x,w⟩ := selected r p (fun c => !y c) (by simp [g])
      (by obtain ⟨c,m,e⟩ := b; exact ⟨c,m,by simp [e]⟩)
    have j (c : Box d) :
        1 * hit c x = (if y c then 1 else 0) * hit c x +
                        (if !y c then 1 else 0) * hit c x := by
      cases y c <;> simp
    have f := ev x
    simp only [comb] at f w
    rw [funext j,total_plus] at f
    exact ⟨x,by simp only [comb];omega⟩

theorem rootedWidth (r : Rooted C V) (k : V.length = 1) (p : PrimeList C) :
    width (C++V) id + 1 ≤ C.length := by
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp k
  have e := circuitBound (L:=C++[v]) id (by simp) (rootedLinked r p) (fun t => by
    change tally _ _ % 2 = 0
    have := close r t
    omega)
  rw [List.length_append,List.length_singleton] at e;omega

theorem effective (h : Obstruction C V) : width (C++V) id + 1 ≤ C.length :=
  rootedWidth h.1 h.2.1 h.2.2.1

end Ternary.DawnDim
