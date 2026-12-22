import Ternary.FlarePickAlpha

/-! The even-line subspace of a ternary array, with weighted prefix boxes. -/
namespace Ternary.HaloPure
open Lower Chart EmberPattern FlarePick DawnMix
set_option maxHeartbeats 2800000

abbrev Tile := Side × Side × Side × Nat
def u (b : Tile) := b.1
def v (b : Tile) := b.2.1
def w (b : Tile) := b.2.2.1
def rate (b : Tile) := b.2.2.2

def Balanced (F : Array3) :=
    (∀ j k, tri (fun i => F i j k)%2 = 0) ∧
    (∀ i k, tri (fun j => F i j k)%2 = 0) ∧
    (∀ i j, tri (fun k => F i j k)%2 = 0)

private theorem edge (a b : I → Nat) (ha : tri a%2 = 0) (hb : tri b%2 = 0)
    (p : ∀ i, i ≠ 2 → a i%2 = b i%2) (i : I) : a i%2 = b i%2 := by
  by_cases e : i = 2
  · have := p 0 (by decide);have := p 1 (by decide)
    rw [e];unfold tri at ha hb;omega
  exact p i e

theorem determined (F G : Array3) (a : Balanced F) (b : Balanced G)
    (e : ∀ i j k, i ≠ 2 → j ≠ 2 → k ≠ 2 → F i j k%2 = G i j k%2)
    (i j k) : F i j k%2 = G i j k%2 := by
  apply edge _ _ (a.2.2 i j) (b.2.2 i j) _ k;intro l hl
  apply edge _ _ (a.2.1 i l) (b.2.1 i l) _ j;intro t ht
  exact edge _ _ (a.1 t l) (b.1 t l) (fun s hs => e s t l hs ht hl) i

private def corner (F : Array3) (i j k : I) : Tile :=
  (.omitOne (1-i), .omitOne (1-j), .omitOne (1-k), F i j k)

def basis (F : Array3) : List Tile :=
  [corner F 0 0 0, corner F 0 0 1, corner F 0 1 0, corner F 0 1 1,
   corner F 1 0 0, corner F 1 0 1, corner F 1 1 0, corner F 1 1 1]

private theorem corners (F : Array3) (i j k : I) (hi : i ≠ 2) (hj : j ≠ 2) (hk : k ≠ 2) :
    arr (basis F) u v w rate i j k = F i j k := by
  have e : ∀ a : I, a ≠ 2 → a = 0 ∨ a = 1 := by decide
  rcases e i hi with rfl|rfl <;> rcases e j hj with rfl|rfl <;> rcases e k hk with rfl|rfl <;>
    simp [arr,basis,corner,total_cons,u,v,w,rate,Side.hit]

private theorem wideBasis (F : Array3) :
    wide (basis F) u ∧ wide (basis F) v ∧ wide (basis F) w := by
  have e (j : I) : size (.omitOne j) = 2 := by revert j;decide
  simp [wide,basis,corner,u,v,w,e]

/-- Completion costs zero in each of the two prices. -/
theorem completion (F : Array3) (a : Balanced F) :
    (∀ i j k, arr (basis F) u v w rate i j k%2 = F i j k%2) ∧
    left (basis F) u v w rate = 0 ∧ tax (basis F) u v w rate = 0 := by
  have h := wideBasis F
  have b : Balanced (arr (basis F) u v w rate) := evenLines (m:=rate) h.1 h.2.1 h.2.2
  refine ⟨determined _ _ b a (fun i j k hi hj hk => by rw [corners F i j k hi hj hk]),?_⟩
  have e (j : I) : size (.omitOne j) = 2 := by revert j;decide
  simp [left,tax,basis,total_cons,corner,u,v,w,cheap,singles,e]

variable {α : Type} {A : List α} {f g h : α → Side} {m : α → Nat}

private theorem rotate (A : List α) (f g h : α → Side) (m : α → Nat) :
    arr A g h f m = (fun j k i => arr A f g h m i j k) := by
  funext j k i;unfold arr;apply congrArg (total A);funext b;ac_rfl

theorem balancedOfLines (a : ∀ j k, lineVal A f g h m j k%2 = 0)
    (b : ∀ j k, lineVal A g h f m j k%2 = 0)
    (c : ∀ j k, lineVal A h f g m j k%2 = 0) : Balanced (arr A f g h m) := by
  have e (k i) := (lineMod A g h f m k i).trans (b k i)
  have d (i j) := (lineMod A h f g m i j).trans (c i j)
  rw [rotate A f g h] at e
  rw [rotate A g h f,rotate A f g h] at d
  exact ⟨fun j k => (lineMod A f g h m j k).trans (a j k),fun i k => e k i,d⟩

end Ternary.HaloPure
