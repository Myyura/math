import DiskFullerene

-- This assignment fails unless the complete quantified statement is proved.
example : DiskFullerene.MainStatement := DiskFullerene.main_theorem

#print DiskFullerene.MainStatement
#print axioms DiskFullerene.main_theorem
#print axioms DiskFullerene.six_lower
#print axioms DiskFullerene.PrimalSplice.upperBound
#print axioms DiskFullerene.equality_iso
#print axioms DiskFullerene.SixTable.complete

-- Corollary 7 and the spanning subgraphs in the application.
#print DiskFullerene.HexagonMatching
#print DiskFullerene.Construction.subEdge
#print DiskFullerene.TwoDegrees
#check DiskFullerene.hexagon_matching_iff
#check DiskFullerene.Construction.deletion_connected
#check DiskFullerene.degree_set_subgraph
#check DiskFullerene.degree_set_examples
#print axioms DiskFullerene.hexagon_matching_iff
#print axioms DiskFullerene.Construction.deletion_connected
#print axioms DiskFullerene.degree_set_subgraph
#print axioms DiskFullerene.degree_set_examples
#print axioms DiskFullerene.Construction.deletion_inventory
