import Ternary.TiliaSplit

/-! Complete each component by exactly one occurrence. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem hit_append (I J : Ax) (x y : W) :
    hitOn (I ++ J) x y = hitOn I x y * hitOn J x y := by
  induction I with
  | nil => simp [hitOn]
  | cons i I ih => simp only [List.cons_append,hitOn,ih];split <;> simp

theorem agree_hit (p : Agree I x y) (t : W) : hitOn I x t = hitOn I y t := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [hitOn,hitOn,p i List.mem_cons_self,ih (fun k hk => p k (List.mem_cons_of_mem _ hk))]

theorem agree_test (p : Agree I x y) (t : W) : hitOn I t x = hitOn I t y := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [hitOn,hitOn,p i List.mem_cons_self,ih (fun k hk => p k (List.mem_cons_of_mem _ hk))]

theorem fixed_sum {a' b' c' : W} (P : I.Perm (J ++ K)) (u : Agree J a' b') (v : Agree K a' c')
    (g : Fixed A K x) :
    freq I A a' = hitOn K x c' * freq J A b' := by
  unfold freq
  rw [←total_scale]
  apply total_eq
  intro w hw
  rw [hit_perm P,hit_append,agree_test u,agree_test v,agree_hit (g w hw),Nat.mul_comm]

theorem Split.count (e : Split I L J K A B x y) (d : I.Nodup) (h : Valid I L)
    (s t : W) : let m := hitOn K x t * freq J A s + hitOn J y s * freq K B t
    m = 0 ∨ m = 2 := by
  let w : W := fun i => if i ∈ J then s i else t i
  have u : Agree J w s := fun _ hi => ite_eq_left hi
  have v : Agree K w t := fun i hi =>
    ite_eq_right (fun g => (e.nodup d).2.2 i g hi)
  have eq : freq I L w = freq I A w + freq I B w := by
    unfold freq
    rw [total_perm e.words];simp [total]
  have z := h w
  rw [eq,fixed_sum e.axes u v e.left,fixed_sum e.flip.axes v u e.right] at z
  exact z

theorem Split.valid (e : Split I L J K A B x y) (d : I.Nodup) (h : Valid I L) :
    Valid J (y :: A) := by
  obtain ⟨s,sx,sy⟩ := common J x y
  obtain ⟨t,tx,ty⟩ := common K x y
  have u := inside e.hx J s
  have v := inside e.hy K t
  have z := e.count d h s t
  dsimp only at z;rw [tx,sy,Nat.one_mul,Nat.one_mul] at z
  have eq : freq K B t = 1 := by omega
  intro w
  have p := e.count d h w t
  dsimp only at p;rw [tx,eq,Nat.one_mul,Nat.mul_one,Nat.add_comm] at p
  exact p

end Ternary.Tilia
