import Ternary.JuncoRejoin

/-! Sum the losses over disjoint small colours with the actual occurrence multiplicities. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem swap_totals {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    total A (fun a => total B (f a)) = total B (fun b => total A (fun a => f a b)) := by
  induction A with
  | nil => simp [total_const]
  | cons a l ih => simp only [total_cons,total_plus,ih]

theorem size_total (L : Fam) (i : Nat) (a : Z) :
    size L i a = total L (fun w => if w i = a then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    unfold size part at *
    by_cases e : x i = a <;> simp [e,ih,Nat.add_comm]

theorem total_eq {α : Type} {S : List α} {f g : α → Nat} (e : ∀ x ∈ S, f x = g x) :
    total S f = total S g := congrArg List.sum (List.map_congr_left e)

variable {z : W}

def Cheap (I : Ax) (L : Fam) (z : W) :=
  ∀ w ∈ L, ∀ i ∈ I, ∀ k ∈ I, w i = z i → w k = z k → i = k

theorem Cheap.bound (r : Cheap I L z) (d : I.Nodup) :
    total I (fun i => size L i (z i)) ≤ L.length := by
  simp only [size_total]
  rw [swap_totals I L (fun i w => if w i = z i then 1 else 0)]
  have one (w : W) (hw : w ∈ L) : total I (fun i => if w i = z i then 1 else 0) ≤ 1 := by
    by_cases e : ∃ i ∈ I, w i = z i
    · obtain ⟨i,hi,u⟩ := e
      have zero : total (I.erase i) (fun k => if w k = z k then 1 else 0) = 0 := by
        have eq : total (I.erase i) (fun k => if w k = z k then 1 else 0) =
            total (I.erase i) (fun _ => 0) := by
          apply total_eq
          intro k hk
          exact ite_eq_right (fun t =>
            erase_ne d hk (r w hw k (List.mem_of_mem_erase hk) i hi t u))
        rw [eq,total_const,Nat.zero_mul]
      rw [total_perm (bring hi),total_cons,zero,ite_eq_left u];decide
    · have eq : total I (fun k => if w k = z k then 1 else 0) =
          total I (fun _ => 0) :=
        total_eq fun k hk => ite_eq_right (fun t => e ⟨k,hk,t⟩)
      rw [eq,total_const,Nat.zero_mul];decide
  simpa only [total_const,Nat.one_mul] using total_le L _ (fun _ => 1) one

theorem Centres.cheap (p : Centres I L z) (s : Normal I L) (h : Valid I L)
    (d : I.Nodup) (n : 4 ≤ I.length) (g : Children I L) : Cheap I L z := by
  intro w hw i hi k hk wi wk
  exact Classical.byContradiction fun ik => p.disjoint s h d n g hk hi ik hw wi wk

theorem Cheap.loss (h : Cheap I (cut L j a) z) (d : I.Nodup) (ab : a ≠ b) :
    total I (fun k => size (part L j b) k (z k)) ≤ size L j b := by
  apply Cheap.bound _ d
  intro w hw
  obtain ⟨r,g⟩ := mem_part.mp hw
  exact h w (mem_cut.mpr ⟨r,by rw [g];exact ab.symm⟩)

theorem loss_balance (L : Fam) (j k : Nat) (b v : Z) :
    size (part L j b) k v + size (cut L k v) j b = size L j b := by
  unfold size;rw [part_cut]
  exact len_cut (part L j b) k v

theorem size_mono (L : Fam) (j k : Nat) (b v : Z) :
    size (cut L k v) j b ≤ size L j b := by
  have := loss_balance L j k b v;omega

end Ternary.Junco
