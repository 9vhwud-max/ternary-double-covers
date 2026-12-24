import Ternary.PipitSum

/-! Restrict mixed completions to a face and integrate the projected mask quantities. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def select (K : Ax) (t : W) (M : Cargo) := M.filter fun b => lit K b t == 1
def active (K : Ax) (t : W) (L : Fam) := L.filter fun w => hitOn K w t == 1

theorem chosen (K : Ax) (t : W) (M : Cargo) (f : Crate → Nat) :
    total (select K t M) f = total M (fun b => lit K b t * f b) := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    unfold select at *
    rcases lit_bit K b t with h|h <;> simp [h,ih,total_cons]

theorem integrate (d : K.Nodup) (M : Cargo) (f : Crate → Nat) :
    FiberPair.weight K (fun t => total (select K t M) f) =
      total M (fun b => bulk K b * f b) := by
  have h : (fun t => total (select K t M) f) =
      fun t => total M (fun b => f b * lit K b t) := by
    funext t;rw [chosen];exact total_eq fun _ _ => Nat.mul_comm _ _
  rw [h,weight_sum K M (fun t b => f b * lit K b t)]
  apply total_eq;intro b _
  rw [wt_scale,sum_lit d,Nat.mul_comm]

def mixin (J : Ax) (s t : W) : W := fun i => if i ∈ J then s i else t i

theorem lit_sub (e : Agree J x y) : lit J b x = lit J b y := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [lit,lit,e i List.mem_cons_self,ih (fun _ hj => e _ (List.mem_cons_of_mem _ hj))]

theorem projections (r : I.Perm (J++K)) (d : I.Nodup) (L : Fam) (M : Cargo) (s t : W) :
    freq I L (mixin J s t) = freq J (active K t L) s ∧
    visits I M (mixin J s t) = visits J (select K t M) s := by
  have u : Agree J (mixin J s t) s := fun i hi => ite_eq_left hi
  have v : Agree K (mixin J s t) t := fun i hi =>
    ite_eq_right (fun hj => (List.nodup_append.mp (r.nodup_iff.mp d)).2.2 i hj i hi rfl)
  constructor
  · rw [freq_perm r]
    induction L with
    | nil => rfl
    | cons b L ih =>
      unfold freq active at *
      simp only [hit_append,agree_test u,agree_test v] at ih
      rcases hit_bit K b t with h|h <;>
        simp [ih,total_cons,hit_append,agree_test u,agree_test v,h]
  · rw [visits_perm r]
    unfold visits; rw [chosen]
    exact total_eq fun b _ => by rw [lit_append,lit_sub u,lit_sub v,Nat.mul_comm]

theorem Fits.restrict (h : Fits I L M) (d : I.Nodup) (r : I.Perm (J++K)) (t : W) :
    Fits J (active K t L) (select K t M) := by
  intro s
  have q := h (mixin J s t)
  have p := projections r d L M s t
  rw [p.1,p.2] at q;exact q

end Ternary.Pipit
