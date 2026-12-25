"""Bounded local collections. All storage and guards lower to ordinary v1."""
from .language import Profile as Base


class Collections(Base):
    def __init__(self,text):
        super().__init__(text)
        self.collections = {}

    def storage(self,line,name,kinds):
        if self.collections.get(name) not in kinds:
            line.fail("declared "+" or ".join(kinds))
        return "ORProofData"+name, "ORProofMeta"+name

    def expand(self,node,line):
        if isinstance(node,list) and len(node)>1 and isinstance(node[1],str) and node[1] in self.collections:
            op,name,*args = node
            if op=="has" and len(args)==1:
                _,mask = self.storage(line,name,("set","map"))
                return ["==",["at",mask,self.expand(args[0],line)],1]
            if op=="size" and not args:
                return self.storage(line,name,("stack",))[1]
        return super().expand(node,line)

    def stmt(self,line,path,main):
        op = line.token
        if op not in ("set","map","stack","push","pop","put","fetch","insert","erase"):
            return super().stmt(line,path,main)
        line.take()
        dest = None
        if op in ("pop","fetch"):
            dest = line.name()
            line.take("=")
        name = line.name()
        if op in ("set","map","stack"):
            args = line.args(line.expr)
            if name in self.collections or name in self.symbols or len(args)!=(1 if op=="set" else 2):
                line.fail("unique collection with capacity and, for map or stack, initial value")
            self.collections[name] = op
            data,meta = self.storage(line,name,(op,))
            body = [["state",meta,["-",0,0] if op=="stack" else ["fill",args[0],0]]]
            if op!="set":
                body.append(["state",data,["fill",*args]])
            return ["group",body]
        if op in ("push","pop"):
            data,count = self.storage(line,name,("stack",))
            if op=="push":
                line.take("=")
                return ["update",[[["at",data,count],line.expr()],[count,["+",count,1]]]]
            return ["group",[["assert",["<",0,count]],["update",[[count,["-",count,1]]]],
                             ["let",dest,["at",data,count]]]]
        kinds = {"put":("map",),"fetch":("map",),"insert":("set",),"erase":("set","map")}
        data,mask = self.storage(line,name,kinds[op])
        line.take("[")
        index = line.expr()
        line.take("]")
        present = ["at",mask,index]
        if op=="fetch":
            return ["group",[["assert",["==",present,1]],["let",dest,["at",data,index]]]]
        writes = [[present,int(op!="erase")]]
        if op=="put":
            line.take("=")
            writes.append([["at",data,index],line.expr()])
        return ["update",writes]
