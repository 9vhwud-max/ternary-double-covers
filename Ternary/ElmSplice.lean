import Ternary.ElmSeed

/-! All-pair roots have only point marks. Their splices conserve the entire odd-window cost. -/
namespace Ternary.Elm
open Lower Cycle CometCore Dawn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Lift SupportCode
variable {r j : Nat} {A : List (Box j)} {B : List (Box r)} {a : Box j}

theorem atomic (h : AllPair a) (x : Window j) :
    oddHit x a = 0 ∨ (∃ t : Point j, hit a t = 1 ∧ ∀ f, mass x f = f t) := by
  induction j with
  | zero => exact .inr ⟨(),rfl,fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨s,b⟩ := a
    obtain ⟨u,y⟩ := x
    cases s with
    | one _ => contradiction
    | omitOne c =>
      cases u with
      | none =>
        left
        simp only [oddHit,vol,show ∀ i, overlap none (.omitOne i) = 2 by decide]
        omega
      | some i =>
        by_cases w : i = c
        · left;simp [oddHit,vol,overlap,Side.hit,w]
        rcases ih (a:=b) h y with z|⟨t,hb,g⟩
        · left;simpa [oddHit,vol,overlap,Side.hit,w] using z
        right
        exact ⟨(i,t),by simp [hit,Side.hit,w,hb], fun f => g fun t => f (i,t)⟩

theorem apartRoot (h : Rooted A [a]) (p : AllPair a) : Apart A a := by
  intro x
  rcases atomic p x with z|⟨t,hb,g⟩
  · rw [z];unfold load;omega
  have q := h.odd t
  rw [show tally [a] t = 1 by simp [tally,hb]] at q
  have := h.hits t
  unfold load oddHit
  rw [g];unfold inner;omega

theorem pureTensor (h : Pure A) (p : Pure B) : Pure (tensor A B) := by
  have aux {j : Nat} (u : Box j) (e : AllPair u) : Pure (attach B u) := by
    induction j with
    | zero => exact p
    | succ j ih =>
      obtain ⟨s,b⟩ := u
      cases s with
      | one _ => contradiction
      | omitOne c =>
        intro y hy
        change y ∈ front (.omitOne c) (attach B b) at hy
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
        exact ih b e v hv
  intro y hy
  obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp hy
  exact aux u (h u hu) y e

theorem pureInsert (h : Pure (a::A)) {b : Box r} (g : Pure (b::B)) :
    Pure (insert A a b B) := by
  intro y hy
  rcases List.mem_append.mp hy with w|w
  · exact pureTensor (A:=A) (B:=[b])
      (fun u hu => h u (List.mem_cons_of_mem _ hu))
      (by intro u hu;rw [List.mem_singleton.mp hu];exact g _ List.mem_cons_self) y w
  · exact pureTensor (A:=[a]) (B:=B)
      (by intro u hu;rw [List.mem_singleton.mp hu];exact h _ List.mem_cons_self)
      (fun u hu => g u (List.mem_cons_of_mem _ hu)) y w

theorem twiceInsert (h : Rooted A [a]) {b : Box r} (g : Twice (b::B)) :
    Twice (insert A a b B) := by
  have q : Rooted (b::B) [] := by
    exact ⟨by simp,fun t => by have := g t;omega,
      fun t => by have := g t;change _ = 0;omega⟩
  have y := insertRooted h q
  rw [show tensor [a] ([] : List (Box r)) = [] from
    List.length_eq_zero_iff.mp (by rw [len_tensor];simp)] at y
  simpa using close y

end Ternary.Elm
