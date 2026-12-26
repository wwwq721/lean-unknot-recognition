import MyMathProject.TopologyPilot.HKLocal

/-!
# Haken recognition in S³

Main statements and their outstanding hypotheses. A chart of the knot
exterior is part of the input. The PL domain is given explicitly.
The atlas compatibility and normalization are not proved for arbitrary inputs.
The executables take face pairings, not planar diagrams.
-/

#check HKLocal.classify
#check HKLocal.yes
#check HKLocal.reject
#check HKLocal.no
#print HKLocal.OneTrace
#print HKLocal.NormalizeQuad
#check HKBoundary.recognize
#check HKSearch.recognize
#check HKShear.sphere_core_to_boundary
#check HKRim.pl_disk
#check HKRim.oriented_compression
#check HKDirect.pl_isotopy
#check HKRoundChart.regular
#check HKDirect.compression_iff
#check HKRim.essential_disk_iff
#check HKMulti.no_essential
#check HKDirect.negative
#check HKDirect.weak
#check HKDirect.general
#check HKDirect.marked
#check HKDirect.b5
#check HKDirect.solid_unknot
#print HKRim.NormalizePL
#print HKRim.NormalizeWeak
#print HKCenter.CompatibleOn
#print HKRim.Compression
#print PoincareMT.M76.PLDomain