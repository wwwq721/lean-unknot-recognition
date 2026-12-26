import MyMathProject.TopologyPilot.HKIncidence
import MyMathProject.TopologyPilot.HKTileCorner
import MyMathProject.TopologyPilot.HKRank

/-!
# Local sides, actual cell incidence, and mod-two differences

Two ways of listing all sides: by their ambient tetrahedral face and
corner, or by the normal disc holding them. The reindexing counts
individual copies, even for non-simplicial identifications.
-/
namespace HKCells
noncomputable section
open HKTile HKSearch HKConnect HKIncidence
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

abbrev All (x : Vec t) := (f : Face t) × (v : Vertex) × Arcs x f v
def onDisc (d : Discs x) (p : Vertex × Vertex) : Prop := arcPiece d.1.2 p.1 p.2 = 1
instance (d : Discs x) (p : Vertex × Vertex) : Decidable (onDisc d p) := by
  unfold onDisc; infer_instance

abbrev Flags (x : Vec t) := (d : Discs x) × {p : Vertex × Vertex // onDisc d p}

def pack : Flags x → All x
  | ⟨d,⟨⟨f,u⟩, h⟩⟩ => ⟨(d.1.1,f),u,arcOf d (d.1.1,f) u rfl h⟩

def unpack : All x → Flags x
  | ⟨f,u,a⟩ => ⟨host a,⟨(f.2,u),(arc_spec a).2⟩⟩

theorem pack_unpack (j : All x) : pack (unpack j) = j := by
  rcases j with ⟨⟨i,f⟩,u,a⟩
  have hx : (host a).1.1 = i := (arc_spec a).1
  have aux (i : Fin t) (a : Arcs x (i,f) u)
      (e : (host a).1.1 = i) : pack (unpack ⟨(i,f),u,a⟩) = ⟨(i,f),u,a⟩ := by
    rcases a with ⟨⟨k,l⟩,z,m⟩
    change k = i at e
    subst i
    simp only [pack,unpack]
    congr 2
    exact arc_host_injective rfl
  exact aux i a hx

def flags (x : Vec t) : Flags x ≃ All x where
  toFun := pack
  invFun := unpack
  left_inv := by rintro ⟨⟨c,j⟩, ⟨⟨f,u⟩,h⟩⟩; rfl
  right_inv := pack_unpack

theorem flagged (d : Discs x) (a : Vertex → Vertex → B)
    (h : ∀ f u, arcPiece d.1.2 f u ≠ 1 → a f u = 0) :
    (∑ p : {p // onDisc d p}, a p.val.1 p.val.2) = ∑ f, ∑ u, a f u := by
  rw [← Fintype.sum_prod_type' a]
  have s := Fintype.sum_subtype_add_sum_subtype (onDisc d) (fun p => a p.1 p.2)
  have hz : (∑ p : {p // ¬ onDisc d p}, a p.val.1 p.val.2) = 0 :=
    Finset.sum_eq_zero fun p _ => h _ _ p.property
  rw [hz,add_zero] at s
  exact s

variable (hc : compatible x) (hm : Matches P x) (O : Orientation P)

def vals (c : Vertices P x → B) : ArcFun x :=
  fun _ _ a => arcValue hc hm O c a

theorem total_reindex (c : Vertices P x → B) (b : Discs x → B) :
    (∑ f : Face t, ∑ v : Vertex, ∑ a : Arcs x f v,
      b (owner a) * arcValue hc hm O c a) =
    ∑ d : Discs x, b d * (∑ f : Vertex, ∑ v : Vertex, discValue hc hm O c d f v) := by
  let h : All x → B := fun a => b (owner a.2.2) * arcValue hc hm O c a.2.2
  have eq : (∑ a : All x, h a) = ∑ f : Face t, ∑ v : Vertex, ∑ a : Arcs x f v,
      b (owner a) * arcValue hc hm O c a := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _
  rw [← eq, ← (flags x).sum_comp h, Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [← flagged d (discValue hc hm O c d) (by
    intro f u hu; simp [discValue,hu]), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨f,u⟩,hu⟩ _
  change arcPiece d.1.2 f u = 1 at hu
  simp only [discValue,dite_eq_left hu]
  rfl

def dual (p : Pairing P x) : (Discs x → B) →ₗ[B] (Edges P x → B) where
  toFun := difference p
  map_add' := by
    intro c d
    funext e
    cases e <;> simp [difference, add_add_add_comm]
  map_smul' := by
    intro r c
    funext e
    cases e <;> simp [difference, mul_add]

def primal : (Vertices P x → B) →ₗ[B] (Edges P x → B) where
  toFun := fun c => getEdges P (vals hc hm O c)
  map_add' := by
    intro c d
    funext e
    cases e <;> simp [getEdges,vals,arcValue, ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> split <;> simp
  map_smul' := by
    intro r c
    funext e
    cases e <;> simp [getEdges,vals,arcValue, Finset.mul_sum]

end
end HKCells
